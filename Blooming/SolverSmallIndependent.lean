import SolverSmallSigned

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Deform (Allowed Gap place)
variable {α : Type} [Fintype α] {p : α → Point} {K : Set (Set α)} {d : ℝ}
    {F : Set α} {u : α → ℝ}

def charge (i : α) (a : ℝ) (j : α) := if i = j then a else 0

theorem independent {i j k : α} (e : i ≠ j) (u : i ≠ k)
    (l : 0 < d) (g : Gap K p d) (h : F ∈ K) (a : i ∈ F) (b : j ∈ F) (c : k ∈ F)
    {x y : ℝ} (r : x • (p i - p k) - y • (p j - p k) = 0) : x = 0 := by
  let z := fun w => charge i x w - charge j y w - charge k (x-y) w
  have t : Deform.total z = 0 := by
    simp only [Deform.total,z,sum_sub_distrib]
    simp [charge]
  have q : place p z = 0 := by
    simp only [place,z,sub_smul,sum_sub_distrib]
    simp only [charge,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
    rw [sub_smul]
    simp only [smul_sub] at r
    rw [← r]
    abel
  have m : ∀ w ∉ F, z w = 0 := by
    intro w k'
    have s : i ≠ w := by rintro rfl; contradiction
    have t : j ≠ w := by rintro rfl; contradiction
    have o : k ≠ w := by rintro rfl; contradiction
    simp [z,charge,s,t,o]
  simpa [z,charge,e.symm,u.symm] using zero_signed l g h m t q i

#print axioms independent

end TriangleTree.SmallTest
