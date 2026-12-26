import SolverBookBound
import SolverBookScaled

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Balance.Zigzag

variable {E X : Type} [Fintype E] [DecidableEq X] {n : ℕ} {r s : ℝ}
    (e : X ≃ Fin n) (G : Incidence E n) (S : Space r n) (a : s*s=1)

theorem cap_line {i : ℕ} (u : i < n) : (G.track S a).line i ≤ (n:ℝ)+1 := by
  change interceptAt r s i ≤ _
  have q : (i:ℝ)+1 ≤ n := by exact_mod_cast u
  linarith only [q,abs_le.mp (S.aim a u)]

theorem cap_lever (x : X) (k : Cut n) :
    |lever e (G.track S a) k x| ≤ (n:ℝ)+1 := by
  rw [lever]
  split
  · obtain ⟨p,q,t⟩ := Balance.Zigzag.order k
    have b := (G.track S a).intercept_bounds (p.trans q) t
    rw [abs_le]
    constructor <;> linarith only [b,positive_line G S a (p.trans (q.trans_le t)),
      positive_line G S a (e x).isLt,cap_line G S a (e x).isLt,
      cap_line G S a (show stop k-1 < n by omega)]
  simp only [abs_zero]
  positivity

theorem cap_height (α : Cut n → ℝ) (v : ∀ k, |α k| ≤ 1) (x : X) :
    |2*SaddleMount.AcyclicStress.lift (lever e (G.track S a)) α x| ≤ 2*((n:ℝ)+1)^2 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : Cut n, ((n:ℝ)+1) := by
      apply sum_le_sum
      intro k _
      simpa only [one_mul] using SaddleMount.Pair.abs_prod (v k) (cap_lever e G S a x k)
    _ = ((n-1:ℕ):ℝ)*((n:ℝ)+1) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1)^2 := by
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have l : ((n-1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
      linarith only [l]

#print axioms cap_height
end TriangleTree.Book.Attach
