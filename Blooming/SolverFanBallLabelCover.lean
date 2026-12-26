import SolverFanBallSurfaceTags

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Block
variable {n : ℕ} {μ : ℝ} {ι : Type} (M : Profile n μ) (D : Fill.Mesh ι n)
    (free : Fin (n+1) → Prop) {V : Set Point}

theorem skin_subset
    (panel : ∀ z : ℝ, z = 0 ∨ z = 1 → ∀ i, convexHull ℝ (vertices (tile M D z i)) ⊆ V)
    (wall : ∀ i, free i → Fill.union (strip M i) ⊆ V) : skin M free ⊆ V := by
  rw [skin,cap_union M D]
  refine union_subset (union_subset (iUnion_subset (panel 0 (.inl rfl)))
    (iUnion_subset (panel 1 (.inr rfl)))) ?_
  rintro x ⟨i,h,k⟩
  exact wall i h ((strip_image M i).subset k)

theorem panel_subset {z : ℝ} (a : z = 0 ∨ z = 1) (i : ι) :
    convexHull ℝ (vertices (tile M D z i)) ⊆ skin M free := by
  rw [skin,cap_union M D]
  apply Subset.trans _ subset_union_left
  rcases a with rfl|rfl
  · exact Subset.trans (subset_iUnion (fun t => convexHull ℝ (vertices (tile M D 0 t))) i)
      subset_union_left
  exact Subset.trans (subset_iUnion (fun t => convexHull ℝ (vertices (tile M D 1 t))) i)
    subset_union_right

theorem strip_subset (i : Fin (n+1)) (a : free i) : Fill.union (strip M i) ⊆ skin M free := by
  rw [← strip_image]
  exact fun _ e => .inr ⟨i,a,e⟩
end Block

namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} (C : Casing I μ)

theorem coverL : Block.skin C.L C.left.layout.free ⊆ Fill.union C.surface := by
  apply Block.skin_subset C.L (Fill.hubs .left (left_size I))
  · exact fun z h x => C.either z h (.inr (.inl x))
  intro i a
  obtain ⟨j,rfl⟩ := (Border.left_iff (orderL I) i).mp a
  exact C.rims (.inr (.inl j))

theorem coverR : Block.skin C.R C.right.layout.free ⊆ Fill.union C.surface := by
  apply Block.skin_subset C.R (Fill.hubs .right (right_size I))
  · exact fun z h x => C.either z h (.inr (.inr x))
  intro i a
  rcases (Border.right_iff (orderR I) i).mp a with rfl|⟨j,rfl⟩
  · exact C.links
  exact C.rims (.inr (.inr j))

theorem coverRow (i : A I) : Block.skin (C.rows i) (fun j => j ≠ 0) ⊆ Fill.union C.surface := by
  apply Block.skin_subset (C.rows i) (Fill.rays (n:=rowTurns i+2) (by omega))
  · exact fun z h x => C.either z h (.inl (.inl ⟨i,x⟩))
  intro j a
  rcases (Border.fan_iff j).mp a with rfl|⟨x,rfl⟩
  · exact C.rims (.inl (.inr (.inl i)))
  exact C.rims (.inl (.inl (.inl ⟨i,x⟩)))

theorem coverCol (i : B I) : Block.skin (C.cols i) (fun j => j ≠ 0) ⊆ Fill.union C.surface := by
  apply Block.skin_subset (C.cols i) (Fill.rays (n:=colTurns i+2) (by omega))
  · exact fun z h x => C.either z h (.inl (.inr ⟨i,x⟩))
  intro j a
  rcases (Border.fan_iff j).mp a with rfl|⟨x,rfl⟩
  · exact C.rims (.inl (.inr (.inr i)))
  exact C.rims (.inl (.inl (.inr ⟨i,x⟩)))

theorem cover : C.carrier ⊆ Fill.union C.surface :=
  union_subset (union_subset C.coverL (iUnion_subset C.coverRow))
    (union_subset C.coverR (iUnion_subset C.coverCol))

#print axioms cover
end Casing
end TriangleTree.Book.Jacket
