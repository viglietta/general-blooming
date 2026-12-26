import GridIndexedRailTime

noncomputable section
namespace PairedInteger.PathList
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair Wing Approx.Quant
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n k m e B p : X → ℕ} {g : ∀ x, Fin (n x) → V}
  {h : ∀ x, Hub (Fin (n x))} {l r : X → V}

abbrev Arrow := Shot × V × V
def arrowCode (a : Arrow) := pairWords (shotCode a.1) (ecode a.2)

def arrow {α : Type} (g : α → V) (K : ℕ) (w : Window α) : Arrow :=
  (shot g K w,unit (g w.x) (g w.a) (g w.c) K,unit (g w.y) (g w.d) (g w.l) K)

def deliver (b : Boundary) (a : Arrow) : Boundary :=
  let z := shoot (b.a,b.c) a.1
  ⟨z.1,b.a,z.2,b.c,a.2.1,a.1.rearNormal,b.ac,a.2.2⟩

theorem deliver_time : Computes
    (fun y : Boundary × Arrow => pairWords (boundaryCode y.1) (arrowCode y.2))
    (fun y => boundaryCode (deliver y.1 y.2)) := by
  let c := fun y : Boundary × Arrow => pairWords (boundaryCode y.1) (arrowCode y.2)
  have t := Computes.source c
  have b : BoundaryQ c Prod.fst := t.fst
  obtain ⟨u,d,h⟩ := shot_time
  have v : Computes c (fun y => ecode (shoot (y.1.a,y.1.c) y.2.1)) := by
    apply (((b.a.pair b.c).pair t.snd.fst).map d).change
    intro x
    exact h ((x.1.a,x.1.c),x.2.1)
  have a : VecQ c (fun y => (shoot (y.1.a,y.1.c) y.2.1).1) := v.fst
  have q : VecQ c (fun y => (shoot (y.1.a,y.1.c) y.2.1).2) := v.snd
  have ab : VecQ c (fun y => y.2.2.1) := t.snd.snd.fst
  have ac : VecQ c (fun y => y.2.1.rearNormal) := t.snd.fst.snd.snd.snd
  have cd : VecQ c (fun y => y.2.2.2) := t.snd.snd.snd
  exact BoundaryQ.mk a b.a q b.c ab ac b.ac cd

theorem deliver_eq {α : Type} (g : α → V) (K : ℕ) (b : Boundary) (ws : List (Window α)) :
    (ws.map (arrow g K)).foldl deliver b = Wing.fold g K b ws := by
  induction ws generalizing b with
  | nil => rfl
  | cons a ws ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    rfl

theorem deliver_limit {n : ℕ} (g : Fin n → V) (K : ℕ) (b : Boundary)
    (ws : List (Window (Fin n))) (l t : List Arrow) (h : ws.map (arrow g K) = l++t) :
    (boundaryCode (l.foldl deliver b)).length ≤
      405*chainSize ((pack vcode (List.ofFn g)).length+(boundaryCode b).length) K ws.length + 1012 := by
  have q : (ws.take l.length).map (arrow g K) = l := by
    rw [List.map_take,h,List.take_left]
  rw [← q,deliver_eq]
  have h₀ := (tail_limit vcode (List.ofFn g) [] (k:=(pack vcode (List.ofFn g)).length)
    (by rw [List.append_nil])).2
  exact boundary_length (fold_size K _ (List.length_take_le' ..)
    (fun i => (v_height (h₀ (g i) (List.mem_ofFn.mpr ⟨i,rfl⟩))).mono (Nat.le_add_right ..))
    (boundary_height (Nat.le_add_left ..)))

variable {w : ∀ x, Window (Fin (n x))} {ws : ∀ x, List (Window (Fin (n x)))} {b : X → Boundary}

theorem arrow_time (t : Table s g) (a : Tally s k)
    (q : Computes s (fun x => windowCode (w x))) :
    Computes s (fun x => arrowCode (arrow (g x) (k x) (w x))) := by
  have u := t.point (a:=fun x => (w x).a) q.fst.fst.fst
  have x := t.point (a:=fun x => (w x).x) q.fst.snd.fst
  have c := t.point (a:=fun x => (w x).c) q.fst.snd.snd
  have d := t.point (a:=fun x => (w x).d) q.snd.fst.fst
  have y := t.point (a:=fun x => (w x).y) q.snd.snd.fst
  have l := t.point (a:=fun x => (w x).l) q.snd.snd.snd
  exact (to_shot (w:=w) t a q).pair (((x.axis u c a).free).pair (y.axis d l a).free)

theorem arrows_time (t : Table s g) (a : Tally s k)
    (q : Computes s (fun x => pack windowCode (ws x))) :
    Computes s (fun x => pack arrowCode ((ws x).map (arrow (g x) (k x)))) := by
  let c := fun x => windowCode (m:=n x)
  let ctx := Computes.extend s c
  have grid : Table ctx (n:=fun i => n i.1) (fun i => g i.1) := t.weaken c
  have v := arrow_time (s:=ctx) (n:=fun i => n i.1) (k:=fun i => k i.1) (g:=fun i => g i.1)
    (w:=fun i => i.2) grid (a.weaken c) (Computes.inner s c)
  exact each (s:=s) (A:=fun x => Window (Fin (n x))) (D:=fun _ => Arrow)
    (f:=c) (l:=ws) (j:=fun _ => arrowCode) (fun x => arrow (g x) (k x)) q v

theorem chain_time (b : Tally s B) (a : Tally s k) (l : Tally s n) :
    Tally s (fun x => chainSize (B x) (k x) (n x)) :=
  let u := ((Tally.const s 10).mul a).add (Tally.const s 16)
  let g := (b.add ((Tally.const s 4).mul u)).add (Tally.const s 1)
  let j := (Tally.const s 3).mul b
  let c := fun {q : X → ℕ} (h : Tally s q) => ((Tally.const s 63).mul h).add (Tally.const s 22)
  let m := j.add (l.mul (c g))
  (m.add (j.add (l.mul (c (m.add g))))).add u

theorem full_fold (t : Table s g) (a : Tally s k) (p : BoundaryQ s b)
    (q : Computes s (fun x => pack windowCode (ws x))) :
    BoundaryQ s (fun x => Wing.fold (g x) (k x) (b x) (ws x)) := by
  have u := arrows_time (ws:=ws) t a q
  have c : Tally s (fun x => (ws x).length) := by
    simpa only [List.length_map] using packedLength u
  have z := chain_time ((Tally.length t).add (Tally.length p)) a c
  have cost := ((Tally.const s 405).mul z).add (Tally.const s 1012)
  apply (fold_time (u:=deliver) (f:=boundaryCode) (g:=arrowCode) (a:=b)
    (l:=fun x => (ws x).map (arrow (g x) (k x))) deliver_time p u cost
    (fun x => deliver_limit (g x) (k x) (b x) (ws x))).change
  intro x
  rw [deliver_eq]

#print axioms full_fold
end PairedInteger.PathList
end
