import SolverSampleShellFrame
import SolverFanBallCaps
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Mounted
open Set Polygon
variable {n : ℕ} (A : Mounted n) {s : Fin (n+1) → ℝ}
  {x : A.shape.Fits μ} {h : Bounded μ s}

def sheet := convexHull ℝ (range A.vertex)

theorem compact : IsCompact A.sheet :=
  (finite_range A.vertex).isCompact_convexHull ℝ

include A in
theorem large : 2 ≤ n := by
  by_contra! e
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;>
    exact A.shape.separate 0 (by decide)

theorem pin_zero (i : Fin (n+1)) :
    Block.mark (A.add x s h) i 0 0 = A.vertex i :=
  base (A:=A) (x:=x) (s:=s) (h:=h) (u:=i) (b:=false)

theorem tiled {ι : Type} (D : Fill.Mesh ι n) :
    Block.physical (A.add x s h) '' Block.cap (A.add x s h) 0 =
      Fill.union (D.face A.vertex) := by
  rw [Block.cap_image _ D ⟨le_rfl,zero_le_one⟩,Block.tile]
  simp only [pin_zero]

theorem front_eq :
    Block.physical (A.add x s h) '' Block.cap (A.add x s h) 0 = A.sheet := by
  apply Subset.antisymm
  · rw [A.tiled (Fill.rays A.large)]
    exact Fill.face_subset _ _ (convex_convexHull _ _) (fun i =>
      subset_convexHull ℝ _ ⟨i,rfl⟩)
  apply convexHull_min _ ((Block.physical_blend _).image (Block.cap_convex _ _))
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨(Block.corner_on (A.add x s h) ⟨le_rfl,zero_le_one⟩ i).1,rfl⟩,A.pin_zero i⟩

theorem tube (a : P ∈ Block.solid (A.add x s h)) :
    ∃ Q ∈ A.sheet, dist P Q ≤ 10*SaddleShell.radius μ := by
  obtain ⟨U,p,rfl⟩ := a
  let T := A.add x s h
  have l : thickness μ ≤ SaddleShell.radius μ/2 :=
    (SaddleShell.thickness x.small (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity)))).le
  obtain ⟨z,w,v,r⟩ := T.F.cell_tube (x:=U.1) (y:=U.2.1) (p:=U.2.2) p T.positive l
  rw [← A.front_eq (s:=s) (x:=x) (h:=h)]
  refine ⟨_,⟨(z,w,0),⟨v,rfl⟩,rfl⟩,?_⟩
  apply le_of_sq_le_sq _ (by have := SaddleShell.radius_pos x.small.1; positivity)
  refine (sq_lower _ _).trans ?_
  simp only [Block.physical,Placement.rigid,placed,zero_mul]
  exact r

#print axioms front_eq
#print axioms tube
end Mounted
end TriangleTree.Book.Jacket
