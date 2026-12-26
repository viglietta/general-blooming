import SolverBookPrecision
import SolverBookFinish
import SolverBookAllowance

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Attach

variable {δ : ℝ} {P Q X Y : V} {v : Blade I → ℝ} {f g : Face} {θ : ℝ}

variable (w : |δ| ≤ 3) (lo : r^2 ≤ δ)
    (i : A I) (j : B I) (p : (rowChart S T w i).contains P)
    (q : (colChart S T w j).contains Q)

include lo p q

theorem stage_gap (u : Stage S T v) :
    Front.Far r (leftAt S i (v (.inl i)) P) (rightAt T j (v (.inr j)) Q) := by
  rcases u with ⟨_,h,rfl⟩|b
  · exact chart S T w lo i j p q h
  rcases b.cross with c|c
  · rw [c]
    exact releaseL S T w lo i j p q (b.span _).1 (b.span _).2
  obtain ⟨L,R,f,a,d,e,_⟩ := scenario S T w lo i j p q
  rw [c,a,d,e]
  exact f.released_right_gap (b.span _).1

theorem stage_height (x : ℝ) : (leftAt S i x P).y ≤ 2*(1/r) := by
  obtain ⟨L,_,f,a,_,_,_⟩ := scenario S T w lo i j p q
  rw [a]
  exact share_high f.l f.left x

omit p q in
theorem precise (u : Stage S T v) (z : Fine r θ) :
    Separate S T w θ v i j := by
  intro P Q p q e
  have b := z.row (binding I S T) (row_cone S T w i p (v (.inl i)))
    (stage_height S T w lo i j p q _)
  rw [e] at b
  apply stage_gap S T w lo i j p q u
  rw [abs_sub_comm,abs_sub_comm (leftAt _ _ _ _).y,abs_sub_comm (leftAt _ _ _ _).z]
  exact b

#print axioms precise
end TriangleTree.Book.Clear
