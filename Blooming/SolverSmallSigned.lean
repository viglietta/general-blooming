import SolverDeformGap
import SolverSmallUniform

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

theorem zero_signed (l : 0 < d) (g : Gap K p d) (h : F ∈ K)
    (r : ∀ i ∉ F, u i = 0) (t : Deform.total u = 0) (y : place p u = 0) :
    ∀ i, u i = 0 := by
  have a : Allowed K (Deform.rem u 0) := by
    refine ⟨fun i => sub_nonneg.mpr (min_le_left _ _),F,h,?_⟩
    intro i j
    simp [Deform.rem,r i j]
  have b : Allowed K (Deform.rem 0 u) := by
    refine ⟨fun i => sub_nonneg.mpr (min_le_left _ _),F,h,?_⟩
    intro i j
    simp [Deform.rem,r i j]
  have eq := Deform.total_rem (u:=u) (v:=0) (by rw [t]; simp [Deform.total])
  have m := g.homogeneous a b Deform.reduced eq
  rw [Deform.place_rem,y,show place p 0 = 0 by simp [place],sub_self,norm_zero] at m
  have e : Deform.total (Deform.rem u 0) ≤ 0 := nonpos_of_mul_nonpos_right m l
  intro i
  have v := (Finset.single_le_sum (f:=Deform.rem u 0) (fun j _ => a.pos j)
    (mem_univ i)).trans e
  rw [eq] at e
  have w := (Finset.single_le_sum (f:=Deform.rem 0 u) (fun j _ => b.pos j)
    (mem_univ i)).trans e
  simp only [Deform.rem,Pi.zero_apply,sub_nonpos] at v w
  exact le_antisymm (v.trans (min_le_right _ _)) (w.trans (min_le_right _ _))

#print axioms zero_signed

end TriangleTree.SmallTest
