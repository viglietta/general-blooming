import Disk

noncomputable section
namespace SaddleKin
variable {n T M E K : ℝ}

theorem heights_near {Yi Yj y z qi qj : ℝ}
    (pi : Projected n M E Yi y qi) (pj : Projected n M E Yj z qj)
    (hn : 1 ≤ n) (ht : 2*n < T) (hy : Yi ≤ Yj) (hj : Yj ≤ -T)
    (hm : 2*E ≤ M) (he : 0 ≤ E) (hsc : 5*n*M ≤ 3*E*T) (hnz : |y-z| ≤ 1) :
    Yj-1/2 ≤ z ∧ 0 ≤ qi ∧ qi ≤ 2*M ∧ 0 ≤ qj ∧ qj ≤ 2*M ∧ qj-7*E ≤ qi := by
  have ⟨_, hi₀, hi₁, ci, ci₁, yi, ei⟩ := projected_bounds pi hn (by linarith) hm he
  have ⟨hb, hj₀, hj₁, cj, _, yj, ej⟩ := projected_bounds pj hn (by linarith) hm he
  have hp : 0 ≤ M := by linarith
  have e : (cj-ci)*(-Yj) ≤ 5*n := by
    nlinarith [(abs_le.mp yi).2, (abs_le.mp yj).1, (abs_le.mp hnz).1,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ci₁)]
  have f : (cj-ci)*M ≤ 3*E := by
    apply le_of_mul_le_mul_right _ (show 0 < -Yj by linarith)
    linarith [mul_le_mul_of_nonneg_right e hp, mul_le_mul_of_nonneg_left hj he]
  refine ⟨hb,hi₀,hi₁,hj₀,hj₁,?_⟩
  linarith [(abs_le.mp ei).1,(abs_le.mp ej).2]

namespace Side
variable {L δ : ℝ} (d : Side) (s : Scale n T M E K L δ) {i j : ℕ}
  {p u : V} {r t η : ℝ}

theorem transverse_gap (hj : 1 ≤ j) (hji : j < i) (hin : (i:ℝ) ≤ n)
    (hp : d.Panel s i p) (hu : d.Panel s j u)
    (hr : -K ≤ 2*r) (stage : 2*|t| ≤ K ∨ r = d.flat s i)
    (hsc : 5*n*M ≤ 3*E*T) (hs : η ≤ 1) (hη : 2*η ≤ 1/(20*n))
    (near : |d.Y (d.rotate s i r p) - d.Y (d.rotate s j t u)| ≤ η) :
    η < d.X (d.rotate s i r p) - d.X (d.rotate s j t u) := by
  have hi : 1 ≤ i := by omega
  have hjn := (show (j:ℝ) ≤ i by exact_mod_cast hji.le).trans hin
  have ⟨hpi, hfi, _⟩ := d.panel_move s hi hin hp r
  have ⟨hpj, hfj, _⟩ := d.panel_move s hj hjn hu t
  have ⟨hl,hu',hd⟩ := factor_order s.kpos.le (by linarith [s.tiny,s.kpos])
    (d.norm_axis s hi hin).1 (d.norm_axis s hi hin).2 (d.norm_axis s hj hjn).1
    (d.rate_bound s hi hin) (d.error s hi hin r) (d.error s hj hjn t) hr stage

  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hn := npos s
  have ht := Tlarge s
  have hY := (center_bounds hn ht hj₁ hjn).2
  have hY' : center n T i ≤ center n T j := by
    apply le_of_mul_le_mul_right _ hn
    rw [center_mul hn, center_mul hn]
    have hle : (j:ℝ) ≤ i := by exact_mod_cast hji.le
    nlinarith
  have ⟨hy, ai, bi, aj, bj, eq⟩ :=
    heights_near hpi hpj (nlarge s) ht hY' hY (by linarith [s.small,s.err]) s.err hsc
      (near.trans hs)
  have hg := (d.mount s).ahead hj hji hin hy
  have e := gap_loss ai bi aj bj s.kpos.le s.err eq hl hu' hd
  have hmargin : margin n = 2*(1/(20*n)) := by unfold margin; ring
  have p₁ := d.plate s hi hin
  have p₂ : (d.mount s).A i ≤ 1 := by linarith [p₁.A₁,s.tiny]
  have p₃ := mul_le_mul_of_nonneg_left (abs_le.mp near).1 p₁.A₀
  have p₄ := mul_le_mul_of_nonneg_right p₂ ((abs_nonneg _).trans near)
  unfold Chain.F line at hg hfi hfj
  linarith only [p₃,p₄,hg,hfi,hfj,hmargin,hη,s.budget,e]

end Side
end SaddleKin
