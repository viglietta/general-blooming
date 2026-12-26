import ShellPhase

namespace SaddleShell
noncomputable section
open Real

namespace Panel

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {B m : Option ι} {C n : Option κ} {P Q : Point} {i j : ι} {k : κ}
  {t T τ μ φ : ℝ}

def Sized (L : ι → Side) (μ t : ℝ) : Prop :=
  t ∈ Set.Icc ((μ^10)^2) ((1+μ^4)*(μ^10)^2) ∧
  ∀ i, 0 < (L i).shift → μ^10*μ/3 < (L i).shift

theorem sized_inset (F : Panel L μ) (G : Panel K μ)
    (hf : Sized L μ t) (hg : Sized K μ T) (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9)) :
    4/5*(μ^10)^2 < inset φ t T ∧ inset φ t T < 13/10*(μ^10)^2 := by
  have h0 := F.small.1
  refine inset_bounds (by positivity) ⟨hf.1.1,?_⟩ ⟨hg.1.1,?_⟩ hφ
  · exact hf.1.2.trans (mul_le_mul_of_nonneg_right
      (by linarith [quarter_power F.small]) (sq_nonneg _))
  · exact hg.1.2.trans (mul_le_mul_of_nonneg_right
      (by linarith [quarter_power G.small]) (sq_nonneg _))

theorem unchanged (hP : Material L B P m) (ht : 0 < t)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1) (he : trace L t P m τ = placed t P) :
    ∀ u, trace L t P m u = placed t P := by
  intro u
  cases m with
  | none => rfl
  | some i =>
    obtain ⟨x,y,p⟩ := P
    have h : p*τ*t = p*t := congrArg (fun Z : Point => Z.2.2) he
    have he' := mul_right_cancel₀ ht.ne' h
    have hp : p = 0 := (mul_eq_zero.mp
      (show p*(τ-1) = 0 by linarith)).resolve_right (sub_ne_zero.mpr hτ.2.ne)
    subst p
    simp [trace,placed,pose_fixed]

theorem meeting (F : Panel L μ) (G : Panel K μ)
    (hf : Sized L μ t) (hg : Sized K μ T)
    (hφ : φ ∈ Set.Icc (4*π/9) (5*π/9))
    (hj : -(L j).shift = inset φ t T) (hk : -(K k).shift = inset φ T t)
    (hP : Material L B P m) (hQ : Material K C Q n)
    (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (h : sectionAt (L j) (trace L t P m τ) =
      inLeaf φ (sectionAt (K k) (trace K T Q n τ)).1
        (sectionAt (K k) (trace K T Q n τ)).2) :
    (∀ u, trace L t P m u = placed t P) ∧
    (∀ u, trace K T Q n u = placed T Q) ∧
    (L j).slack P.1 P.2.1 P.2.2 = 0 ∧
    (K k).slack Q.1 Q.2.1 Q.2.2 = 0 ∧ P.2.2 = Q.2.2 := by
  have h0 := F.small.1
  have ht := lt_of_lt_of_le (by positivity) hf.1.1
  have hT := lt_of_lt_of_le (by positivity) hg.1.1
  have hF := F.sized_inset G hf hg hφ
  have hG := G.sized_inset F hg hf hφ
  have h1 := trace_wedge hP ht hτ j (fun i hi => by
    rw [hj]
    exact (scale_clearance F.small (hf.2 i hi) hf.1 hF.1).1)
  have h2 := trace_wedge hQ hT hτ k (fun i hi => by
    rw [hk]
    exact (scale_clearance G.small (hg.2 i hi) hg.1 hG.1).1)
  obtain ⟨e1,e2,rest⟩ := wedge_contact (by rw [hj,hk]; exact miter hφ _ _)
    ht hT h1 h2 h
  exact ⟨unchanged hP ht hτ e1, unchanged hQ hT hτ e2, rest⟩

theorem inward (F : Panel L μ) (hf : Sized L μ t)
    (hj : 4/5*(μ^10)^2 < -(L j).shift)
    (hP : Material L B P m) (hfront : (trace L t P m 0).2.2 = 0) :
    0 ≤ (sectionAt (L j) (trace L t P m 0)).1 ∧
    ((sectionAt (L j) (trace L t P m 0)).1 = 0 →
      P.2.2 = 0 ∧ (L j).slack P.1 P.2.1 0 = 0) := by
  have h0 := F.small.1
  have ht := lt_of_lt_of_le (by positivity) hf.1.1
  have hw := trace_wedge hP ht (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
    j (fun i hi => (scale_clearance F.small (hf.2 i hi) hf.1 hj).1)
  have hz : (sectionAt (L j) (trace L t P m 0)).2 = 0 := hfront
  unfold Wedge at hw
  rw [hz,zero_mul] at hw
  refine ⟨nonneg_of_mul_nonneg_left hw.1 ht, fun he => ?_⟩
  obtain ⟨he',hs⟩ := hw.2 (by rw [he,zero_mul])
  rw [he'] at hfront
  have hp := (mul_eq_zero.mp (show P.2.2*t = 0 from hfront)).resolve_right ht.ne'
  exact ⟨hp,by rw [hp] at hs; exact hs⟩

end Panel
end
end SaddleShell
