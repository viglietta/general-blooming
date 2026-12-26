import Clearance
namespace SaddleKin.Side
noncomputable section
variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ)
  {i : ℕ} {p : V} {r : ℝ}

theorem diagonal (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hp : d.Panel s i p)
    (big : 100*n ≤ M) (tall : 100*n ≤ T) (hr : 0 ≤ r) :
    let z := d.rotate s i r p;
    -5*n ≤ d.X z - d.Y z ∧
      (r = d.flat s i → 10*n ≤ d.X z - d.Y z) := by
  intro z
  obtain ⟨c,w,x,hc,hc',hw,hx,rfl⟩ := hp
  have ⟨hy,fg,_⟩ := d.core_move s hi hin hx r
  let q := Q M K x
  have hq : M/2 ≤ q := by unfold q; linarith [s.small,(abs_le.mp hx.2.2).1]
  have hq' : q ≤ 3*M/2 := by unfold q; linarith [s.small,(abs_le.mp hx.2.2).2]
  have pos : 0 < q := by linarith [s.big]
  let u := d.rotate s i r x
  have hI : 0 < (d.mount s).I i :=
    (intercept_bound s (by exact_mod_cast hi : (1:ℝ) ≤ i) hin (d.base_bound s)).1
  have hA := d.plate s hi hin
  have hA' : (d.mount s).A i ≤ 1 := by linarith [hA.A₁,s.tiny]
  have hcore : -2*n + q*d.gapFactor s i r ≤ d.X u - d.Y u := by
    have a := mul_le_mul_of_nonneg_left (abs_le.mp hy).2
      (by linarith : 0 ≤ 1 - (d.mount s).A i)
    unfold Chain.F line at fg
    unfold u q
    linarith [mul_nonneg (npos s).le hA.A₀]
  have hgap : -20*K ≤ d.gapFactor s i r := by
    have hu : 0 ≤ U (d.Dvec s i) r := div_nonneg (by positivity) (chart_pos _ _).le
    linarith [(abs_le.mp (d.error s hi hin r)).1]
  have weak : -5*n ≤ d.X u - d.Y u := by
    linarith [mul_le_mul_of_nonneg_left hgap pos.le,
      mul_le_mul_of_nonneg_left hq' s.kpos.le,s.move,npos s]
  have strong : r = d.flat s i → 10*n ≤ d.X u - d.Y u := by
    intro hf
    have fl : 1/2 ≤ d.gapFactor s i r := hf.symm ▸ d.flat_bound s hi hin
    linarith [mul_le_mul_of_nonneg_left fl pos.le,s.big]

  have ⟨hw₀,hw₁⟩ := d.hinge_range s hi hin hw
  have hhinge : 10*n ≤ (d.mount s).F i w - w := by
    linarith [s.big,(abs_le.mp hw₁).1]
  have ⟨e,f⟩ := d.mix (d.centerPt s i w) u c
  have ⟨e₁,f₁⟩ := d.hinge_gap s i w
  rw [e₁] at e
  rw [f₁] at f
  have mv := interpolate_turn _ _ x _ _ c (d.pinned s i r w)
  change d.rotate s i _ _ = add _ (sm c u) at mv
  unfold z
  rw [mv,e,f]
  have blend : ∀ a, a ≤ 10*n → a ≤ d.X u - d.Y u →
      a ≤ (1-c)*(d.mount s).F i w + c*d.X u - ((1-c)*w + c*d.Y u) := by
    intro a h₀ h₁
    linarith only [mul_le_mul_of_nonneg_left (h₀.trans hhinge) (sub_nonneg.mpr hc'),
      mul_le_mul_of_nonneg_left h₁ hc]
  exact ⟨blend _ (by linarith [s.big]) weak,fun h => blend _ le_rfl (strong h)⟩

end
end SaddleKin.Side
