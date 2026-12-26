import SolverShellShiftGauge

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open SaddleKin
open SaddleShell (Point sqDist)
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 512

def separation (b : ℕ) := gapBits (capacity b)+bits b*47
@[irreducible] def Apart (b : ℕ) (P Q : Point) := (tiny (separation b))^2 ≤ sqDist P Q

variable {b : ℕ} {P Q : Point}

theorem Apart.symm (h : Apart b P Q) : Apart b Q P := by
  unfold Apart at *
  rw [SaddleShell.sq_symm]
  exact h

theorem shrink (h : (tiny (gapBits (capacity b)))^2 ≤ sqDist P Q) : Apart b P Q := by
  unfold Apart
  have l : gapBits (capacity b) ≤ separation b := Nat.le_add_right _ _
  exact (pow_le_pow_left₀ (tiny_pos _).le (tiny_anti l) 2).trans h

theorem from_reserve (h : Reserved (capacity b) P Q) : Apart b P Q := by
  unfold Reserved at h
  exact shrink h

theorem coordinate_gap {X Y : V} {r : ℝ} (p : 0 ≤ r)
    (e : ¬ (|X.x-Y.x| ≤ r ∧ |X.y-Y.y| ≤ r ∧ |X.z-Y.z| ≤ r)) :
    r^2 ≤ sqDist (coords X) (coords Y) := by
  by_contra! v
  apply e
  have u {x : ℝ} (h : x^2 ≤ r^2) : |x| ≤ r := (sq_le_sq.mp h).trans_eq (abs_of_nonneg p)
  simp only [coords,sqDist] at v
  refine ⟨u ?_,u ?_,u ?_⟩ <;>
    linarith only [v,sq_nonneg (X.x-Y.x),sq_nonneg (X.y-Y.y),sq_nonneg (X.z-Y.z)]

theorem far_gap {X Y : V} (e : Front.Far (front b) X Y) : Apart b (coords X) (coords Y) := by
  unfold Apart
  have a : tiny (separation b) ≤ (front b)^47 := by
    rw [front,one_div_pow,← pow_mul]
    exact tiny_anti (Nat.le_add_left _ _)
  exact (pow_le_pow_left₀ (tiny_pos _).le a 2).trans
    (coordinate_gap (X:=X) (Y:=Y) ((tiny_pos _).le.trans a) e)

#print axioms shrink
#print axioms far_gap
end FreeNet.Distributed.Twelve.ShellScale.Local
