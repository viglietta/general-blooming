import SolverSampleShellPolygon
import PolygonOrthoMetric

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Polygon
open SaddlePolygon.Ortho
variable {n : ℕ} {p : Fin (n+1) → XY}

def Ordered (b : Bool) (p : Fin (n+1) → XY) :=
  ∀ i j k, i < j → j < k → 0 < sign b * turn2 (p i) (p j) (p k)

theorem cycle (a b c : XY) : turn2 a b c = turn2 b c a :=
  SaddlePolygon.Boundary.cycle a b c

theorem step (h : 2 ≤ n) (i : Fin (n+1)) : i ≠ i+1 := by
  intro e
  have z := congrArg Fin.val e
  rw [Fin.val_add_one] at z
  split at z
  next g => rw [g,Fin.val_last] at z; omega
  omega

theorem split_at (h : 2 ≤ n) (i : Fin (n+1)) : i-1 ≠ i+1 := by
  intro e
  have z := congrArg Fin.val (sub_add_cancel i 1)
  rw [e,Fin.val_add_one] at z
  split at z
  next g =>
    have u := congrArg Fin.val g
    rw [Fin.val_last,Fin.val_add_one] at u
    split at u <;> omega
  rw [Fin.val_add_one] at z
  split at z
  next g => rw [g,Fin.val_last] at z; omega
  omega

theorem Ordered.side (w : Ordered b p) (i j : Fin (n+1)) (x : j ≠ i) (y : j ≠ i+1) :
    0 < sign b * turn2 (p i) (p (i+1)) (p j) := by
  have h := Fin.val_add_one i
  split at h
  next g =>
    rw [cycle]
    have l : i.val = n := by rw [g,Fin.val_last]
    exact w _ _ _ (by omega) (by omega)
  rcases x.lt_or_gt with a|a
  · rw [cycle,cycle]
    exact w _ _ _ a (by omega)
  exact w _ _ _ (by omega) (by omega)

def after (b : Bool) (C : Chart) := if sign b * C.det < 0 then true else false

theorem Ordered.transfer (w : Ordered b p) (C : Chart) :
    Ordered (after b C) (C.f ∘ p) := by
  intro i j k x y
  have h := w i j k x y
  have e : turn2 (C.f (p i)) (C.f (p j)) (C.f (p k)) =
      C.det * turn2 (p i) (p j) (p k) := C.scale _ _ _
  have z : sign b * C.det ≠ 0 :=
    mul_ne_zero (by cases b <;> norm_num [sign]) C.regular
  simp only [Function.comp_apply,e]
  have u : 0 < sign (after b C) * (sign b*C.det) := by
    rcases z.lt_or_gt with f|f
    · rw [after,ite_eq_left f,show sign true = -1 from rfl,neg_one_mul]
      exact neg_pos.mpr f
    rw [after,ite_eq_right f.not_gt,show sign false = 1 from rfl,one_mul]
    exact f
  have v := mul_pos u h
  convert v using 1
  linear_combination -(sign (after b C) * C.det * turn2 (p i) (p j) (p k)) * sign_sq b

def transformed (h : 2 ≤ n) (w : Ordered b p) (C : Chart) : Polygon n where
  p := C.f ∘ p
  clockwise := after b C
  separate := split_at h
  next := step h
  strict := (w.transfer C).side

#print axioms transformed
end Polygon
end TriangleTree.Book.Jacket
