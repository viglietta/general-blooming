import SolverFanBallTiles

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open FanSample.Deck (vertices)
variable {n : ℕ} {ι : Type} {f : Point → Point} {V : Set Point}

def Blend (f : Point → Point) : Prop :=
  ∀ a b : ℝ, a+b = 1 → ∀ x y : Point, f (a • x + b • y) = a • f x + b • f y

theorem Blend.image (b : Blend f) (c : Convex ℝ V) : Convex ℝ (f '' V) := by
  rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩ a d ha hd e
  exact ⟨_,c h k ha hd e,b _ _ e _ _⟩

theorem Blend.preimage (b : Blend f) (c : Convex ℝ V) : Convex ℝ (f ⁻¹' V) := by
  intro x h y k a d ha hd e
  rw [mem_preimage,b _ _ e]
  exact c h k ha hd e

theorem Blend.hull (b : Blend f) (U : Set Point) :
    f '' convexHull ℝ U = convexHull ℝ (f '' U) := by
  apply Set.Subset.antisymm
  · apply image_subset_iff.mpr
    apply convexHull_min _ (b.preimage (convex_convexHull _ _))
    intro x a
    exact subset_convexHull ℝ _ (mem_image_of_mem f a)
  exact convexHull_min (image_mono (subset_convexHull ℝ _)) (b.image (convex_convexHull _ _))

theorem Blend.tiles (b : Blend f) (D : Mesh ι n) (X : Fin (n+1) → Point) :
    f '' union (D.face X) = union (D.face (f ∘ X)) := by
  rw [union,union,image_iUnion]
  apply congrArg iUnion
  funext i
  rw [b.hull]
  simp only [vertices,Mesh.face,image_insert_eq,image_singleton,Function.comp_apply]

theorem Blend.reflect (b : Blend f) (D : Mesh ι n) (X : Fin (n+1) → Point)
    (cv : Convex ℝ V) (v : ∀ i, X i ∈ V) (inj : InjOn f V)
    (h : f '' V ⊆ union (D.face (f ∘ X))) : V = union (D.face X) := by
  have sub := face_subset D X cv v
  refine Set.Subset.antisymm ?_ sub
  intro x hx
  rw [← b.tiles] at h
  obtain ⟨y,hy,e⟩ := h (mem_image_of_mem f hx)
  rwa [← inj (sub hy) hx e]

#print axioms Blend.reflect
end Fill

namespace Block
variable {n : ℕ} {μ : ℝ}

theorem physical_blend (M : Profile n μ) : Fill.Blend (physical M) := by
  intro a b e x y
  have u : a = 1-b := by linarith only [e]
  rw [u]
  change M.E.f (placed _ (mix3 x y b)) = mix3 _ _ _
  unfold physical
  rw [← M.E.affine]
  apply congrArg M.E.f
  simp only [mix3,placed,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring⟩

#print axioms physical_blend
end Block
end TriangleTree.Book.Jacket
