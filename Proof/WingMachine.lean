import WingTime
import QuantRouteTime

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

def windowCode {m : ℕ} (w : Window (Fin m)) :=
  pairWords (pairWords (pairWords (tag w.a) (tag w.b)) (pairWords (tag w.x) (tag w.c)))
    (pairWords (pairWords (tag w.d) (tag w.f)) (pairWords (tag w.y) (tag w.l)))

variable {X : Type} {s : X → Word} {n k : X → ℕ} {g : ∀ x, Fin (n x) → V}
    {w : ∀ x, Window (Fin (n x))} {ws : ∀ x, List (Window (Fin (n x)))}

theorem to_shot (t : Table s g) (h : Tally s k)
    (r : Computes s (fun x => windowCode (w x))) :
    Computes s (fun x => shotCode (shot (g x) (k x) (w x))) := by
  have a := t.point (a:=fun x => (w x).a) r.fst.fst.fst
  have b := t.point (a:=fun x => (w x).b) r.fst.fst.snd
  have u := t.point (a:=fun x => (w x).x) r.fst.snd.fst
  have c := t.point (a:=fun x => (w x).c) r.fst.snd.snd
  have d := t.point (a:=fun x => (w x).d) r.snd.fst.fst
  have f := t.point (a:=fun x => (w x).f) r.snd.fst.snd
  have y := t.point (a:=fun x => (w x).y) r.snd.snd.fst
  have l := t.point (a:=fun x => (w x).l) r.snd.snd.snd
  have j := ((a.axis b u h).free).cross (a.axis c u h).free
  have m := ((d.axis f y h).free).cross (d.axis l y h).free
  exact (j.pair (b.axis c u h).free).pair (c.pair (m.pair (f.axis u y h).free))

set_option maxHeartbeats 50000 in
theorem shots (t : Table s g) (h : Tally s k)
    (r : Computes s (fun x => pack windowCode (ws x))) :
    Computes s (fun x => pack shotCode ((ws x).map (shot (g x) (k x)))) := by
  let c := fun x => windowCode (m:=n x)
  let ctx := Computes.extend s c
  have grid : Table ctx (n:=fun i => n i.1) (fun i => g i.1) := t.weaken c
  have v := to_shot (s:=ctx) (n:=fun i => n i.1) (k:=fun i => k i.1) (g:=fun i => g i.1)
    (w:=fun i => i.2) grid (h.weaken c) (Computes.inner s c)
  exact each (s:=s) (A:=fun x => Window (Fin (n x))) (D:=fun _ => Shot)
    (f:=c) (l:=ws) (j:=fun _ => shotCode) (fun x => shot (g x) (k x)) r v

theorem wing_pair {b : X → Boundary} (t : Table s g) (h : Tally s k) (p : BoundaryQ s b)
    (r : Computes s (fun x => pack windowCode (ws x))) :
    Computes s (fun x => ecode ((Wing.fold (g x) (k x) (b x) (ws x)).a,
      (Wing.fold (g x) (k x) (b x) (ws x)).c)) := by
  simp only [Wing.fold_eq]
  exact shots_time (z:=fun x => ((b x).a,(b x).c)) (l:=fun x => (ws x).map (shot (g x) (k x)))
    (p.a.pair p.c) (shots t h r)

structure Run where
  count : ℕ
  grid : Fin count → V
  bits : ℕ
  init : Boundary
  windows : List (Window (Fin count))

def Run.code (r : Run) := pairWords (pack vcode (List.ofFn r.grid))
  (pairWords (ones r.bits) (pairWords (boundaryCode r.init) (pack windowCode r.windows)))

def Run.last (r : Run) := Wing.fold r.grid r.bits r.init r.windows

theorem wing_program : ∃ u : Word → Word, PolyTime u ∧
    ∀ r : Run, u r.code = ecode (r.last.a,r.last.c) := by
  have h := Computes.source Run.code
  exact wing_pair (s:=Run.code) (n:=Run.count) (g:=Run.grid) (k:=Run.bits)
    (b:=Run.init) (ws:=Run.windows) h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd

#print axioms wing_program
end PairedInteger.PathList
