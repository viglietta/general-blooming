import SolverBookDevelopmentCourse
import SolverBookReleaseCircle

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
variable {U : Type} [TopologicalSpace U] {L K : Linkage T} {s t : U} {ε : ℝ}

theorem angle_pos (K : Linkage T) (i : ι) : 0 < radius (coords (K.d i)) :=
  Real.sqrt_pos.mpr (K.length i)

structure Clock (s t : U) where
  value : U → ℝ
  cont : Continuous value
  lo : ∀ x, 0 ≤ value x
  hi : ∀ x, value x ≤ 1
  first : value s = 0
  last : value t = 1

namespace Drive

def bearing (R : Drive L s) (i : ι) (x : U) := angle (coords (L.d i)) (R.spin i x)

theorem circle (R : Drive L s) (i : ι) (x : U) : Circle (R.bearing i x) := angle_ok (R.ok i x)

def target (K : Linkage T) (i : ι) := angle (coords (K.d i)) (K.goal i)

theorem target_ok (K : Linkage T) (i : ι) : Circle (target K i) := angle_ok (K.finish i)

structure Nearby (R : Drive L s) (K : Linkage T) (t : U) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε < 1
  gap : ∀ i, i ≠ T.root → Close (target K i-R.bearing i t) ε

variable (R : Drive L s) (K : Linkage T) (C : Clock s t)

def sought (t : U) (i : ι) := if i=T.root then R.bearing i t else target K i

theorem sought_ok (t : U) (i : ι) : Circle (R.sought K t i) := by
  unfold sought
  split
  · exact R.circle i t
  exact target_ok K i

variable {R K}

theorem Nearby.all (a : Nearby R K t ε) (i : ι) :
    Close (R.sought K t i-R.bearing i t) ε := by
  rw [sought]
  split
  · exact (Close.same _).widen a.nonneg
  · exact a.gap _ (by assumption)

variable (R K)

def bearingAt (i : ι) (x : U) :=
  adjust (R.bearing i x) (R.bearing i t) (R.sought K t i) (C.value x)

theorem estimate (a : Nearby R K t ε) (i : ι) (x : U) :
    Circle (R.bearingAt K C i x) ∧
      Close (R.bearingAt K C i x-R.bearing i x) (2*ε) :=
  adjusted (R.circle i x) (R.circle i t) (R.sought_ok K t i)
    (a.all i) a.small (C.lo x) (C.hi x)

def changed (a : Nearby R K t ε) : Drive K s where
  spin i x := back (coords (K.d i)) (R.bearingAt K C i x)
  cont i := corrected_cont _ (angle_cont _ (R.cont i)) C.cont
    (R.circle i) (a.all i) a.small C.lo C.hi
  start i := by
    rw [bearingAt,C.first,before (R.circle i s),bearing,R.start,one_angle]
    simp [back,encode]
  ok i x := back_ok (R.estimate K C a i x).1 (angle_pos K i)

theorem release (a : Nearby R K t ε) (i : ι) (x : U) (u : C.value x = 0) :
    (R.changed K C a).spin i x = back (coords (K.d i)) (R.bearing i x) := by
  change back _ (R.bearingAt K C i x) = _
  rw [bearingAt,u,before (R.circle i x)]

theorem finished (a : Nearby R K t ε) (h : i ≠ T.root) :
    (R.changed K C a).spin i t = K.goal i := by
  change back _ (R.bearingAt K C i t) = _
  rw [bearingAt,C.last,after (R.sought_ok K t i),sought,ite_eq_right h,target]
  exact back_angle _ (angle_pos K i) _

theorem developed (a : Nearby R K t ε) (i : ι) (p : Point) :
    ((R.changed K C a).pose i t).f p = (K.placed K.goal K.finish i).f p := by
  by_cases h : i = T.root
  · rw [h,root,K.root]
  rw [pose,K.parent _ h,K.parent K.finish h]
  change ((R.changed K C a).pose (T.parent i) t).f
    (coords (turnAt (K.d i) ((R.changed K C a).spin i t) (K.o i) (point p))) =
      (K.placed K.goal K.finish (T.parent i)).f
        (coords (turnAt (K.d i) (K.goal i) (K.o i) (point p)))
  rw [developed a (T.parent i) _,R.finished K C a h]
termination_by T.rank i
decreasing_by exact T.drops i h

#print axioms developed
#print axioms estimate
end Drive
end TriangleTree.Book.Development
