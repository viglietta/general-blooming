import ShellChart

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ}

def Ports.attach (H : Ports ι) (i : ι) (u p : ℝ) : Point :=
  ((1-u)*H.a i+u*H.b i,1,p)

theorem Ports.on_attach (H : Ports ι) {i : ι} {P : Point}
    (h : P ∈ H.block (some i)) (he : P.2.1 = 1) :
    ∃ u ∈ UnitRange, P = H.attach i u P.2.2 := by
  have hd := sub_pos.mpr (H.length i)
  have hx : P.1 ∈ Icc (H.a i) (H.b i) := h.1
  let u := (P.1-H.a i)/(H.b i-H.a i)
  have hu : u*(H.b i-H.a i) = P.1-H.a i := div_mul_cancel₀ _ hd.ne'
  refine ⟨u,⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (by linarith [hx.2])⟩,?_⟩
  exact Prod.ext (show P.1 = (1-u)*H.a i+u*H.b i by linarith) (Prod.ext he rfl)

structure Family (H : Ports ι) (μ : ℝ) where
  panel : ∀ m, Model (H.block m) μ
  root : ι → Fin ((panel none).n+1)
  blade : ∀ i : ι, Fin ((panel (some i)).n+1)
  rootRef : ∀ i u p, (panel none).outline.edge (root i) u p = H.attach i u p
  leafRef : ∀ i u p, (panel (some i)).outline.edge (blade i) u p = H.attach i u p
  corners : ∀ i u p, (u = 0 ∨ u = 1) → (p = 0 ∨ p = 1) →
    (panel (some i)).mark (blade i) u p = (panel none).mark (root i) u p
  φ : ι → ℝ
  angle : ∀ i, φ i ∈ Icc (4*π/9) (5*π/9)
  droot : ∀ i, -((panel none).K (root i)).shift =
    inset (φ i) (panel none).t (panel (some i)).t
  dleaf : ∀ i, -((panel (some i)).K (blade i)).shift =
    inset (φ i) (panel (some i)).t (panel none).t
  proj : ι → Point → ℝ × ℝ
  rootBasis : ∀ i Z, proj i ((panel none).E.f Z) =
    sectionAt ((panel none).K (root i)) Z
  leafBasis : ∀ i Z, proj i ((panel (some i)).E.f Z) =
    inLeaf (φ i) (sectionAt ((panel (some i)).K (blade i)) Z).1 Z.2.2
  η : ℝ
  far : 100*μ < η
  clearance : ∀ i j, i ≠ j → ∀ P ∈ (panel (some i)).front, ∀ Q ∈ (panel (some j)).front,
    η^2 ≤ sqDist P Q

namespace Family
variable (F : Family H μ)

theorem joined (i : ι) (u p : ℝ) :
    (F.panel (some i)).mark (F.blade i) u p = (F.panel none).mark (F.root i) u p := by
  rw [(F.panel (some i)).bilinear,(F.panel none).bilinear,
    F.corners i 0 0 (.inl rfl) (.inl rfl),F.corners i 0 1 (.inl rfl) (.inr rfl),
    F.corners i 1 0 (.inr rfl) (.inl rfl),F.corners i 1 1 (.inr rfl) (.inr rfl)]

theorem seam (i : ι) (P : Point) (hp : P ∈ H.block (some i)) (hy : P.2.1 = 1) :
    (F.panel (some i)).chart P = (F.panel none).chart P := by
  obtain ⟨u,hu,he⟩ := H.on_attach hp hy
  have hz : P.2.2 ∈ UnitRange := hp.2.2
  have h1 := (F.panel (some i)).mark_edge (F.blade i) hu hz
  have h2 := (F.panel none).mark_edge (F.root i) hu hz
  rw [F.leafRef,← he] at h1
  rw [F.rootRef,← he] at h2
  exact h1.trans ((F.joined i _ _).trans h2.symm)

theorem root_section (i : ι) (P : Point) (hp : P ∈ H.block none) :
    ∃ r, P.2.2 * inset (F.φ i) (F.panel none).t (F.panel (some i)).t ≤ r ∧
      F.proj i ((F.panel none).chart P) = (r,P.2.2*(F.panel none).t) := by
  let M := F.panel none
  let I := M.K (F.root i)
  let Z := M.localMap P
  have hs : 0 ≤ I.slack Z.1 Z.2.1 Z.2.2 := (M.local_in hp).2 (F.root i)
  have hz : Z.2.2 = P.2.2 := M.local_depth hp
  refine ⟨I.slack Z.1 Z.2.1 0,?_,?_⟩
  · rw [← F.droot,← hz]
    change Z.2.2*(-I.shift) ≤ _
    unfold Side.slack at hs ⊢
    linarith
  · change F.proj i (M.E.f (placed M.t Z)) = _
    rw [F.rootBasis]
    simp only [sectionAt,placed,hz]
    rfl

theorem leaf_section (i : ι) (P : Point) (hp : P ∈ H.block (some i)) :
    ∃ r, P.2.2 * inset (F.φ i) (F.panel (some i)).t (F.panel none).t ≤ r ∧
      (r = P.2.2 * inset (F.φ i) (F.panel (some i)).t (F.panel none).t → P.2.1 = 1) ∧
      F.proj i ((F.panel (some i)).chart P) = inLeaf (F.φ i) r (P.2.2*(F.panel (some i)).t) := by
  let M := F.panel (some i)
  let I := M.K (F.blade i)
  let Z := M.localMap P
  have hs : 0 ≤ I.slack Z.1 Z.2.1 Z.2.2 := (M.local_in hp).2 (F.blade i)
  have hz : Z.2.2 = P.2.2 := M.local_depth hp
  refine ⟨I.slack Z.1 Z.2.1 0,?_,?_,?_⟩
  · rw [← F.dleaf,← hz]
    change Z.2.2*(-I.shift) ≤ _
    unfold Side.slack at hs ⊢
    linarith
  · intro he
    rw [← F.dleaf,← hz] at he
    change I.slack Z.1 Z.2.1 0 = Z.2.2*(-I.shift) at he
    have h0 : I.slack Z.1 Z.2.1 Z.2.2 = 0 := by unfold Side.slack at he ⊢; linarith
    obtain ⟨u,_,hu⟩ := M.edge_inverse (F.blade i) hp h0
    rw [F.leafRef] at hu
    exact congrArg (fun W : Point => W.2.1) hu
  · change F.proj i (M.E.f (placed M.t Z)) = _
    rw [F.leafBasis]
    simp only [sectionAt,placed,hz]
    rfl

def charts : StarCharts H where
  chart m := (F.panel m).chart
  continuous m := (F.panel m).chart_cont
  injective m := (F.panel m).chart_inj
  seam := F.seam
  μ := μ
  η := F.η
  small := (F.panel none).F.small
  far := F.far
  front i := (F.panel (some i)).front
  clearance := F.clearance
  tube _ _ hp := (F.panel _).near_front hp
  t := (F.panel none).t
  T i := (F.panel (some i)).t
  φ := F.φ
  ht := (F.panel none).positive
  hT i := (F.panel (some i)).positive
  angle := F.angle
  proj := F.proj
  root_side := F.root_section
  leaf_side := F.leaf_section

def solid := ⋃ m, (F.panel m).physical '' cell (F.panel m).K

theorem charts_solid : F.charts.solid = F.solid := by
  unfold StarCharts.solid solid
  exact iUnion_congr (fun m => (F.panel m).chart_image)

theorem ball [Fintype ι] :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ F.solid,
    ∃ s : Metric.sphere center3 (1/2) ≃ₜ F.charts.surface,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  ⟨F.charts.ballHomeo.trans (Homeomorph.setCongr F.charts_solid),
   F.charts.sphereHomeo,fun _ => rfl⟩

end Family
end
end SaddleShell
