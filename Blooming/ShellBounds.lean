import ShellLayers

namespace SaddleShell
noncomputable section

variable {μ η S t T A B D E s c p x : ℝ}

theorem span_gain (S t : ℝ) : spanLen S t = S+gain S t 0 := by
  simp [gain,spanLen]

theorem gain_ratio (hA : 0 < A) (hAB : A ≤ B) (t : ℝ) :
    A*gain A t 0 ≤ B*gain B t 0 := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hgn := gain_nonneg (hA.trans_le hAB) t h0
  have hle := gain_antitone hA hAB t h0
  nlinarith [gain_eq A t h0, gain_eq B t h0]

theorem bridge_support (hA : 0 < A) (hAB : A ≤ B) (ht : 0 < t)
    (hc : c*B < A) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hx : x ≤ p*(B+c*gain A t 0)) : x < spanLen B t := by
  have hB := hA.trans_le hAB
  have h0 : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have h := mul_lt_mul_of_pos_right hc (gain_pos hA ht h0)
  have hc' : c*gain A t 0 < gain B t 0 := by
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith [gain_ratio hA hAB t]
  have hl : 0 < spanLen B t := by unfold spanLen; positivity
  rcases hp.1.eq_or_lt with he | hpos
  · rw [← he,zero_mul] at hx
    exact hx.trans_lt hl
  exact hx.trans_lt ((mul_lt_mul_of_pos_left
    (show B+c*gain A t 0 < spanLen B t by rw [span_gain]; linarith) hpos).trans_le
    (mul_le_of_le_one_left hl.le hp.2))

theorem bridge_equal (hB : 0 < B) (ht : 0 < t) (hc : c < 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ p*(B+c*gain B t 0)) :
    x < spanLen B t :=
  bridge_support hB le_rfl ht (by nlinarith) hp hx

theorem corner_cos (hμ : 0 < μ) (hs : μ ≤ s) (hu : s^2+c^2 = 1) :
    c ≤ 1-μ^2/2 := by
  nlinarith [sq_nonneg (1-c)]

theorem corner_offsets (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) (hS : 0 < S)
    (hA : (1-μ^4)*S ≤ A) (hB : B ∈ Set.Icc S ((1+μ^4)*S))
    (hc : c ≤ 1-μ^2/2) : c*B < A := by
  have hμ0 := hμ.1
  have hμ2 : μ^2 < 1/4 := by nlinarith [hμ.2]
  have hμ4 : 4*μ^4 < μ^2 := by
    nlinarith [mul_pos (sq_pos_of_pos hμ0) (sub_pos.mpr hμ2)]
  have h := mul_le_mul_of_nonneg_right hc (hS.trans_le hB.1).le
  have h' := mul_le_mul_of_nonneg_left hB.2 (show 0 ≤ 1-μ^2/2 by linarith)
  have h'' : (1-μ^2/2)*(1+μ^4) < 1-μ^4 := by nlinarith [pow_nonneg hμ0.le 6]
  linarith [mul_lt_mul_of_pos_right h'' hS]

theorem bridge_corner (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) (hS : 0 < S)
    (ht : 0 < t) (hA : A ∈ Set.Icc ((1-μ^4)*S) S)
    (hB : B ∈ Set.Icc S ((1+μ^4)*S))
    (hs : μ ≤ s) (hu : s^2+c^2 = 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ p*(B+c*gain A t 0)) :
    x < spanLen B t := by
  have hμ4 := pow_le_pow_left₀ hμ.1.le hμ.2.le 4
  have ha := mul_pos (show 0 < 1-μ^4 by linarith) hS
  exact bridge_support (ha.trans_le hA.1) (hA.2.trans hB.1) ht
    (corner_offsets hμ hS hA.1 hB (corner_cos hμ.1 hs hu)) hp hx

theorem quarter_power (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) :
    μ^4 < 1/100 := by
  have h := pow_le_pow_left₀ hμ.1.le hμ.2.le 4
  linarith

theorem scale_separation (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) :
    1000*μ^10 < μ^3 ∧ μ^10 < μ/1000 := by
  have h0 := hμ.1
  have h7 : μ^7 < 1/1000 := by linarith [pow_le_pow_left₀ h0.le hμ.2.le 7]
  have h9 : μ^9 < 1/1000 := by linarith [pow_le_pow_left₀ h0.le hμ.2.le 9]
  constructor
  · linarith [mul_lt_mul_of_pos_right h7 (show 0 < μ^3 by positivity)]
  · linarith [mul_lt_mul_of_pos_right h9 h0]

theorem scale_tube (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) (hη : 100*μ < η) :
    20*μ^10/μ^2 + 20*μ^10/μ^2 < η ∧ 20*μ^10/μ^2 < μ/2 := by
  have h0 := hμ.1
  have hbound : 20*μ^10/μ^2 < μ/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < μ^2)]
    linarith [(scale_separation hμ).1,show 0 < μ^10 by positivity]
  exact ⟨by linarith,hbound⟩

theorem scale_clearance (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (hA : μ^10*μ/3 < A) (ht : t ∈ Set.Icc ((μ^10)^2) ((1+μ^4)*(μ^10)^2))
    (hD : 4/5*(μ^10)^2 < D) : t^2 < A*D ∧ 3*t/4 ≤ D := by
  have h0 := hμ.1
  have hs : 0 < (μ^10)^2 := by positivity
  have ht' : t ≤ 101/100*(μ^10)^2 := ht.2.trans
    (mul_le_mul_of_nonneg_right (by linarith [quarter_power hμ]) hs.le)
  have h1 : 5*(μ^10)^2 < A := by
    linarith [mul_lt_mul_of_pos_right (scale_separation hμ).2
      (show 0 < μ^10 by positivity),show 0 < μ^10*μ by positivity]
  have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 4/5*(μ^10)^2 by positivity)
  have h3 := mul_lt_mul_of_pos_left hD (lt_trans (by positivity) h1)
  have h4 := pow_le_pow_left₀ (hs.trans_le ht.1).le ht' 2
  constructor
  · linarith [show 0 < μ^40 by positivity]
  · linarith

theorem endpoint_shift {a u v z w : ℝ}
    (hμ : μ ∈ Set.Ioo (0:ℝ) (1/100)) (hS : 0 < S)
    (hD : D ∈ Set.Icc 0 (S*μ/20)) (hE : E ∈ Set.Icc 0 (S*μ/20))
    (hA : A ∈ Set.Icc ((1-μ^4)*S) S)
    (hu : u ∈ Set.Icc μ 1) (hv : v ∈ Set.Icc μ 1)
    (hz : z ∈ Set.Icc (-1:ℝ) 1) (hw : w ∈ Set.Icc (-1:ℝ) 1)
    (ha : a = (A-D*z)/u) :
    D*z+a*u = A ∧ S/2 < a ∧ a < 2*S/μ ∧
    S*μ/3 < E*w+a*v ∧ E*w+a*v < 3*S/μ := by
  have h0 := hμ.1
  have hu0 := h0.trans_le hu.1
  have hae := (eq_div_iff hu0.ne').mp ha
  have hd : D < S/20 := by nlinarith [hD.2,hμ.2]
  have he : E < S/20 := by nlinarith [hE.2,hμ.2]
  have hdz := mul_le_mul_of_nonneg_left hz.1 hD.1
  have hdz' := mul_le_mul_of_nonneg_left hz.2 hD.1
  have h99 : 99/100*S ≤ A := (mul_le_mul_of_nonneg_right
    (show 99/100 ≤ 1-μ^4 by linarith [quarter_power hμ]) hS.le).trans hA.1
  have ha1 : S/2 < a := by
    apply lt_of_mul_lt_mul_right _ hu0.le
    nlinarith [hu.2]
  have ha0 : 0 < a := by linarith
  have ha2 : a < 2*S/μ := by
    rw [lt_div_iff₀ h0]
    nlinarith [hu.1,hA.2]
  refine ⟨by linarith,ha1,ha2,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hw.1 hE.1,
      mul_le_mul_of_nonneg_left hv.1 ha0.le,mul_lt_mul_of_pos_right ha1 h0,hE.2,
      mul_pos hS h0]
  · have hsm : S < S/μ := by rw [lt_div_iff₀ h0]; nlinarith [hμ.2]
    rw [mul_div_assoc] at ha2 ⊢
    linarith [mul_le_mul_of_nonneg_left hv.2 ha0.le,mul_le_mul_of_nonneg_left hw.2 hE.1]

end
end SaddleShell
