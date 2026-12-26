import SolverBookReleaseAngle
import SolverBookDevelopmentBudget

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint.Error (Close)
open Spine (edge radial wedge)
variable {U : Type} [TopologicalSpace U] {s t x : U}
    {L K : Linkage T} {Q : ι → U → Placement}
    {R : Drive L s} {M u A D B δ κ : ℝ}

structure Release (L : Linkage T) (Q : ι → U → Placement) (x : U) (M u : ℝ) where
  rest : ι → Prop
  root : rest T.root
  up : ∀ i, rest i → rest (T.parent i)
  fixed : ∀ i, rest i → ∀ p, (Q i x).f p = p
  blocks : ∀ i, i ≠ T.root → (∀ p, (Q i x).f p = (Q (T.parent i) x).f p) ∨
    rest (T.parent i) ∧ dist ((Q i x).f (L.lower i).apex) (L.lower i).apex ≤ M*u
  speed : 0 ≤ M*u

theorem off_axis (L : Linkage T) (i : ι) :
    0 < radius (wedge (coords (L.d i)) ((L.lower i).apex - coords (L.o i))) := by
  have m := normal_pos (L.joints i).second
  unfold normal edge radial at m
  rw [(L.joints i).lo,(L.joints i).hi] at m
  exact m

namespace Drive
variable (e : R.Follows Q)
include e in

theorem same (j : i ≠ T.root)
    (h : ∀ p, (Q i x).f p = (Q (T.parent i) x).f p) : R.spin i x = 0 := by
  refine still (angle_pos L i) (off_axis L i) ?_
  apply (Q (T.parent i) x).injective
  exact (e i j x (point (L.lower i).apex)).symm.trans (h _)

theorem stationary (j : i ≠ T.root) (h : R.spin i x = 0) (p : Point) :
    (R.pose i x).f p = (R.pose (T.parent i) x).f p := by
  rw [pose,L.parent _ j]
  change (R.pose (T.parent i) x).f
    (coords (turnAt (L.d i) (R.spin i x) (L.o i) (point p))) = _
  rw [h,zero_move]
  rfl

variable (C : Clock s t) (a : R.Nearby K t κ)
    (early : C.value x = 0) (b : Release L Q x M u)

include early in
theorem stationary_new (j : i ≠ T.root) (h : R.spin i x = 0) (p : Point) :
    ((R.changed K C a).pose i x).f p = ((R.changed K C a).pose (T.parent i) x).f p := by
  refine stationary j ?_ _
  rw [R.release K C a _ _ early,bearing,h,one_angle]
  simp [back,encode]

include e early in
theorem untouched (i : ι) (q : b.rest i) (p : Point) :
    ((R.changed K C a).pose i x).f p = p := by
  by_cases j : i = T.root
  · rw [j,root]
    rfl
  have g := same e j (fun t => (b.fixed i q t).trans (b.fixed _ (b.up i q) t).symm)
  rw [stationary_new C a early j g,untouched (T.parent i) (b.up i q) p]
termination_by T.rank i
decreasing_by exact T.drops i j

def roll (K : Linkage T) (i : ι) (p y : Point) :=
  move (K.upper i).hi (K.upper i).lo p y.1 y.2.1

include early e in
theorem rolled (j : i ≠ T.root) (h : b.rest (T.parent i)) (p q : Point) :
    (Q i x).f p = roll L i p (R.bearing i x) ∧
    ((R.changed K C a).pose i x).f q = roll K i q (R.bearing i x) := by
  constructor
  · have w := (e i j x (point p)).trans (b.fixed _ h _)
    rw [show (Q i x).f p = _ from w]
    change _ = coords (turnAt (L.d i) (back (coords (L.d i)) (R.bearing i x)) (L.o i) (point p))
    rw [bearing,back_angle _ (angle_pos L i)]
  rw [pose,K.parent _ j]
  change ((R.changed K C a).pose (T.parent i) x).f (coords
    (turnAt (K.d i) ((R.changed K C a).spin i x) (K.o i) (point q))) = _
  rw [untouched e C a early b _ h,R.release K C a _ _ early]
  rfl

include e in
theorem swing_bound (j : i ≠ T.root) (h : b.rest (T.parent i))
    (d : dist ((Q i x).f (L.lower i).apex) (L.lower i).apex ≤ M*u)
    (w : Fit (L.lower i) A D B) (g : 0 < D) :
    |(R.bearing i x).1|+|1-(R.bearing i x).2.1| ≤ (8*B*M/D)*u := by
  have y := limit_le (w.lo.sub w.hi)
  have z := w.area
  unfold normal edge radial at z
  rw [(L.joints i).lo,(L.joints i).hi] at y z
  have k := (e i j x (point (L.lower i).apex)).trans (b.fixed _ h _)
  rw [show (Q i x).f (L.lower i).apex = _ from k] at d
  exact rate (angle_pos L i) (y.trans_eq (by ring)) g z d

#print axioms rolled
#print axioms swing_bound
end Drive
end TriangleTree.Book.Development
