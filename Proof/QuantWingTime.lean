import QuantWingBound
import WingMachine

namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k : X → ℕ} {g : ∀ x, Fin (n x) → V}
    {w : ∀ x, Window (Fin (n x))} {ws : ∀ x, List (Window (Fin (n x)))} {b : X → Boundary}

theorem head_planes {a b c d x u v r h : X → V}
    (pa : VecQ s a) (pb : VecQ s b) (pc : VecQ s c) (pd : VecQ s d) (px : VecQ s x)
    (m : Tally s k) (pu : VecQ s u) (pv : VecQ s v) (pr : VecQ s r) (ph : VecQ s h) :
    TripleQ s (fun i => headPlanes (a i) (b i) (c i) (d i) (x i) (k i) (u i) (v i) (r i) (h i)) :=
  TripleQ.mk (pr.pencil pu pv (pa.axis pb px m)) (PlaneQ.firstPlane pa pc px pu m)
    (PlaneQ.firstPlane pb pd px ph m)

theorem ignition (t : Table s g) (h : Tally s k) (p : BoundaryQ s b)
    (r : Computes s (fun x => windowCode (w x))) :
    TripleQ s (fun x => (w x).headFront (g x) (k x) (b x)) ∧
    TripleQ s (fun x => (w x).headRear (g x) (k x) (b x)) := by
  have a := t.point (a:=fun x => (w x).a) r.fst.fst.fst
  have z := t.point (a:=fun x => (w x).b) r.fst.fst.snd
  have u := t.point (a:=fun x => (w x).x) r.fst.snd.fst
  have c := t.point (a:=fun x => (w x).c) r.fst.snd.snd
  have d := t.point (a:=fun x => (w x).d) r.snd.fst.fst
  have f := t.point (a:=fun x => (w x).f) r.snd.fst.snd
  have y := t.point (a:=fun x => (w x).y) r.snd.snd.fst
  have l := t.point (a:=fun x => (w x).l) r.snd.snd.snd
  have first := head_planes a z c c u h p.a p.b p.ab c
  exact ⟨first,head_planes d f l u y h p.c p.d p.cd first.point⟩

theorem launch_time (t : Table s g) (h : Tally s k) (p : BoundaryQ s b)
    (r : Computes s (fun x => windowCode (w x))) :
    BoundaryQ s (fun x => (w x).launch (g x) (k x) (b x)) ∧
    BoundaryQ s (fun x => (w x).headBranch (g x) (k x) (b x)) := by
  obtain ⟨f,l⟩ := ignition (w:=w) t h p r
  have a := t.point (a:=fun x => (w x).a) r.fst.fst.fst
  have u := t.point (a:=fun x => (w x).x) r.fst.snd.fst
  have c := t.point (a:=fun x => (w x).c) r.fst.snd.snd
  have d := t.point (a:=fun x => (w x).d) r.snd.fst.fst
  have y := t.point (a:=fun x => (w x).y) r.snd.snd.fst
  have v := t.point (a:=fun x => (w x).l) r.snd.snd.snd
  exact ⟨BoundaryQ.mk f.point p.a l.point p.c (u.axis a c h).free l.right.normal p.ac
    (y.axis d v h).free,BoundaryQ.mk p.b f.point p.d l.point f.base.normal p.bd
    l.right.normal l.base.normal⟩

theorem launched_pair (t : Table s g) (h : Tally s k) (p : BoundaryQ s b)
    (r : Computes s (fun x => windowCode (w x)))
    (q : Computes s (fun x => pack windowCode (ws x))) :
    Computes s (fun x =>
      let z := Wing.fold (g x) (k x) ((w x).launch (g x) (k x) (b x)) (ws x)
      ecode (z.a,z.c)) :=
  wing_pair (ws:=ws) t h (launch_time (w:=w) t h p r).1 q

def launchCode (r : Run) (w : Window (Fin r.count)) := pairWords r.code (windowCode w)

theorem launch_program : ∃ u : Word → Word, PolyTime u ∧
    ∀ (r : Run) (w : Window (Fin r.count)),
      let q := w.launch r.grid r.bits r.init
      let b := w.headBranch r.grid r.bits r.init
      let v := Wing.fold r.grid r.bits q r.windows
      u (launchCode r w) = pairWords (boundaryCode b) (ecode (v.a,v.c)) := by
  let src := fun y : Σ r : Run, Window (Fin r.count) => launchCode y.1 y.2
  have h := Computes.source src
  have t : Table src (n:=fun i => i.1.count) (fun i => i.1.grid) := h.fst.fst
  have bits : Tally src (fun i => i.1.bits) := h.fst.snd.fst
  have init : BoundaryQ src (fun i => i.1.init) := h.fst.snd.snd.fst
  have b := launch_time (s:=src) (n:=fun i => i.1.count) (w:=fun i => i.2) t bits init h.snd
  have v := wing_pair (s:=src) (n:=fun i => i.1.count) (ws:=fun i => i.1.windows)
    t bits b.1 h.fst.snd.snd.snd
  obtain ⟨u,p,q⟩ := b.2.pair v
  exact ⟨u,p,fun r w => q ⟨r,w⟩⟩

#print axioms launch_time
#print axioms launch_program
end PairedInteger.PathList
