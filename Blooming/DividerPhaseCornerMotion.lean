import DividerPhaseCorner
import DividerDrawing

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set Twelve
open scoped Classical

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (G : T.Physical)
  (h0 : T.Safe 0) (h1 : T.Safe 1) {d e : X.layout.Face}
  {M : X.data.Attempt first last} {u : Time} {P Q : Point}

theorem moved_extreme (M : X.data.Attempt first last) (u : Time)
    (hp : P ∈ vertices (X.polygon d)) :
    IsCorner (M.move d u '' X.polygon d) (M.move d u P) := by
  refine ⟨⟨P,hp.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a ha eq
  have f : mix3 x y a = P := by
    symm
    apply Placement.dist_zero
    rw [Placement.mix_dist,← M.rigid _ u _ hp.1 _ hx,← M.rigid _ u _ hp.1 _ hy,
      ← M.rigid _ u _ hx _ hy,← Placement.mix_dist,eq]
    simp [sqDist]
  obtain ⟨rfl,rfl⟩ := hp.2 x hx y hy a ha f
  exact ⟨rfl,rfl⟩

include G h0 h1 in
theorem moving_corners (c : M.clean) (hu : 0 < u.val) (ne : d ≠ e)
    (na : ¬ X.layout.Adj d e) :
    Disjoint (M.move d u '' X.polygon d) (M.move e u '' X.polygon e) ∨
      ∃ P ∈ vertices (X.polygon d) ∩ vertices (X.polygon e),
        M.move d u P = M.move e u P ∧
        (M.move d u '' X.polygon d) ∩ (M.move e u '' X.polygon e) = {M.move d u P} ∧
        IsCorner (M.move d u '' X.polygon d) (M.move d u P) ∧
        IsCorner (M.move e u '' X.polygon e) (M.move d u P) := by
  by_cases empty : Disjoint (M.move d u '' X.polygon d) (M.move e u '' X.polygon e)
  · exact .inl empty
  obtain ⟨w,a,b⟩ := Set.not_disjoint_iff.mp empty
  obtain ⟨p,hp,rfl⟩ := a
  obtain ⟨q,hq,eq⟩ := b
  have h := (c u hu d e p hp q hq).mp eq.symm
  obtain ⟨rfl,link⟩ := (X.net_exact h0 h1 hp hq).mp h
  have v := X.linked_corner G h0 ne na hp link
  have w := X.linked_corner G h0 ne.symm (fun k => na (Or.symm k)) hq (X.labels.sym link)
  refine .inr ⟨p,⟨v,w⟩,eq.symm,?_,X.moved_extreme M u v,eq ▸ X.moved_extreme M u w⟩
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨_,hp,rfl⟩,⟨_,hq,eq⟩⟩)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  have z := (X.net_exact h0 h1 hx hy).mp ((c u hu d e x hx y hy).mp he.symm)
  have same : X.draw d x = X.draw d p :=
    X.single_corner G h0 h1 ne na
      ⟨⟨x,hx,rfl⟩,⟨y,hy,((X.planar_exact h0 h1 hx hy).mpr z).symm⟩⟩
      ⟨⟨p,hp,rfl⟩,⟨p,hq,((X.planar_exact h0 h1 hp hq).mpr ⟨rfl,link⟩).symm⟩⟩
  exact congrArg (M.move d u) (X.planar_injective h1 hx hp same)

#print axioms moving_corners
end FreeNet.Distributed.DividerTree.Slabs.Actual
