import GateTransportShape
import GateGeo
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Transport
open SaddleShell SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open TriangleTree.Book.Jacket.Repaired (Frame)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {α β : Type} {D : Data α} {E : Data β}
    (U : Frame) (q : Same D (U.rows E))


variable {S T : Set Point} {p r : Point}

theorem mix (p r : Point) (v : ℝ) :
    U.f (mix3 p r v) = mix3 (U.f p) (U.f r) v :=
  U.blend (1-v) v (sub_add_cancel _ _) _ _

theorem planar : PlanarFace (U.f '' S) ↔ PlanarFace S := by
  constructor
  · rintro ⟨x,y,h,l⟩
    refine ⟨U.f.symm x,U.f.symm y,U.f.symm.injective.ne h,?_⟩
    intro z hz
    apply mul_left_cancel₀ U.pos.ne'
    rw [← U.sq,← U.sq,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    exact l _ ⟨_,hz,rfl⟩
  rintro ⟨x,y,h,l⟩
  refine ⟨_,_,U.f.injective.ne h,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [U.sq,U.sq,l _ hz]

theorem three (a : HasTriangle S) : HasTriangle (U.f '' S) := by
  obtain ⟨x,hx,y,hy,z,hz,ne,e⟩ := a
  refine ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,_,⟨_,hz,rfl⟩,U.f.injective.ne ne,?_⟩
  exact fun r h => e r (U.f.injective (h.trans (mix U x y r).symm))

theorem corner (a : IsCorner S p) : IsCorner (U.f '' S) (U.f p) := by
  refine ⟨⟨p,a.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r hr e
  obtain ⟨l,k⟩ := a.2 x hx y hy r hr (U.f.injective ((mix U _ _ _).trans e))
  exact ⟨congrArg U.f l,congrArg U.f k⟩

theorem proper (a : ProperFace S T) : ProperFace (U.f '' S) (U.f '' T) := by
  refine ⟨⟨Set.image_mono a.1.1,?_⟩,U.blend.image a.2.1,?_⟩
  · intro e
    apply a.1.2
    intro x hx
    obtain ⟨y,hy,l⟩ := e ⟨x,hx,rfl⟩
    exact U.f.injective l ▸ hy
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r hr ⟨z,hz,e⟩
  have eq := U.f.injective (e.trans (mix U x y r).symm)
  obtain ⟨u,v⟩ := a.2.2 x hx y hy r hr (eq ▸ hz)
  exact ⟨⟨x,u,rfl⟩,⟨y,v,rfl⟩⟩

theorem common_face (a : CommonFace S T) : CommonFace (U.f '' S) (U.f '' T) := by
  rw [CommonFace,U.inter]
  refine ⟨proper U a.1,proper U a.2.1,?_⟩
  rcases a.2.2 with h|⟨x,h,l,k⟩|⟨x,y,ne,h,c,d,e,f,_⟩
  · exact .inl (by rw [h,Set.image_empty])
  · exact .inr (.inl ⟨U.f x,by rw [h,Set.image_singleton],corner U l,corner U k⟩)
  refine .inr (.inr ⟨_,_,U.f.injective.ne ne,?_,corner U c,corner U d,corner U e,corner U f,?_⟩)
  · rw [h,Set.image_image]
    simp only [mix U]
  intro t ht
  exact ⟨no_mid_corner (U.f.injective.ne ne) (corner U c).1 (corner U d).1 ht,
    no_mid_corner (U.f.injective.ne ne) (corner U e).1 (corner U f).1 ht⟩

end ContinuousBlooming.Drawings.Integer.Gate.Transport
end
