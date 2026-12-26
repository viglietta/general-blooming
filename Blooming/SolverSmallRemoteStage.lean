import SolverSmallRemoteFine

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

theorem shift_far {p q u : V} (h : Front.Far r p q)
    (g : |u.x-p.x| ≤ r^47/2 ∧ |u.y-p.y| ≤ r^47/2 ∧ |u.z-p.z| ≤ r^47/2) :
    r^47/2 ≤ dist (coords u) (coords q) := by
  by_contra! m
  simp only [coords,Prod.dist_eq,Real.dist_eq,max_lt_iff] at m
  have k {a b c : ℝ} (l : |a-b| ≤ r^47/2) (e : |a-c| < r^47/2) :
      |b-c| ≤ r^47 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp l,abs_lt.mp e]
  exact h ⟨k g.1 m.1,k g.2.1 m.2.1,k g.2.2 m.2.2⟩

theorem stage_room (w : |δ| ≤ 3) (lo : r^2 ≤ δ)
    (i : A I) (j : B I) (p : (rowChart S T w i).contains P)
    (q : (colChart S T w j).contains Q) (u : Stage S T v) (z : Fine r θ) :
    r^47/2 ≤ dist (coords ((swing (footL I S) (footR I T) θ).move
      (leftAt S i (v (.inl i)) P))) (coords (rightAt T j (v (.inr j)) Q)) :=
  shift_far (stage_gap S T w lo i j p q u) (z.half_row (binding I S T)
    (row_cone S T w i p (v (.inl i))) (stage_height S T w lo i j p q _))

#print axioms stage_room
end TriangleTree.Book.Clear
