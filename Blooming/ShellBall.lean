import ShellGlue

namespace SaddleShell
noncomputable section
open Set Metric Topology

def center3 : Point := (1/2,1/2,1/2)

theorem half_dist (x : ℝ) : |x-1/2| ≤ 1/2 ↔ x ∈ Icc (0:ℝ) 1 := by
  rw [abs_le,mem_Icc]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem half_dist_lt (x : ℝ) : |x-1/2| < 1/2 ↔ 0 < x ∧ x < 1 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem box_ball : box3 = closedBall center3 (1/2) := by
  ext ⟨x,y,z⟩
  simp only [mem_closedBall,center3,Prod.dist_eq,Real.dist_eq,max_le_iff,half_dist]
  rfl

theorem box_sphere : boxSurface = sphere center3 (1/2) := by
  ext P
  have hv : dist P center3 < 1/2 ↔
      (0 < P.1 ∧ P.1 < 1) ∧ (0 < P.2.1 ∧ P.2.1 < 1) ∧ (0 < P.2.2 ∧ P.2.2 < 1) := by
    simp only [center3,Prod.dist_eq,Real.dist_eq,max_lt_iff,half_dist_lt]
  have hw : dist P center3 ≤ 1/2 ↔ P ∈ box3 := by rw [box_ball,mem_closedBall]
  rw [mem_sphere,le_antisymm_iff,hw,← not_lt,hv]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    rcases k with k|k|k|k|k|k <;> linarith
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    by_contra! he
    apply k
    exact ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm he.1),lt_of_le_of_ne h.1.2 he.2.1⟩,
      ⟨lt_of_le_of_ne h.2.1.1 (Ne.symm he.2.2.1),lt_of_le_of_ne h.2.1.2 he.2.2.2.1⟩,
      lt_of_le_of_ne h.2.2.1 (Ne.symm he.2.2.2.2.1),
      lt_of_le_of_ne h.2.2.2 he.2.2.2.2.2⟩

def embedCompact {A B : Set Point} {f : Point → Point}
    (ha : IsCompact A) (hc : ContinuousOn f A) (hi : InjOn f A) (hb : f '' A = B) :
    A ≃ₜ B := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ha
  have he : BijOn f A B := hb ▸ hi.bijOn_image
  have h : Continuous (he.equiv f) := hc.mapsToRestrict he.mapsTo
  exact h.homeoOfEquivCompactToT2

namespace StarCharts
variable {ι : Type*} [Fintype ι] {H : Ports ι} (F : StarCharts H)

def ballHomeo : closedBall center3 (1/2) ≃ₜ F.solid :=
  (Homeomorph.setCongr box_ball.symm).trans
    (embedCompact box3_compact F.continuous_realize F.injective_realize F.image_box)

def sphereHomeo : sphere center3 (1/2) ≃ₜ F.surface :=
  (Homeomorph.setCongr box_sphere.symm).trans
    (embedCompact boxSurface_compact (F.continuous_realize.mono (fun _ h => h.1))
      (F.injective_realize.mono (fun _ h => h.1)) F.image_surface)

theorem boundary_agrees (P : sphere center3 (1/2)) :
    (F.sphereHomeo P : Point) =
      (F.ballHomeo ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) := rfl

theorem embedded : IsClosedEmbedding (box3.domRestrict F.realize) := by
  let : CompactSpace box3 := isCompact_iff_compactSpace.mp box3_compact
  exact F.continuous_realize.domRestrict.isClosedEmbedding F.injective_realize.injective

theorem labelled_ball :
    ∃ b : closedBall center3 (1/2) ≃ₜ F.solid, ∃ s : sphere center3 (1/2) ≃ₜ F.surface,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  ⟨F.ballHomeo,F.sphereHomeo,F.boundary_agrees⟩

end StarCharts
end
end SaddleShell
