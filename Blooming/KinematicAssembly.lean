import KinematicPanel

noncomputable section
namespace SaddleKin

def chart (M δ x : ℝ) := δ*x / (2*M)

namespace Side

variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ)
  {i j : ℕ} {p u : V} {r t : ℝ}

include s in
theorem chart_bound {x : ℝ} (hx : |x| ≤ 5) : 2*|chart M δ x| ≤ K := by
  have h : 0 < M := by linarith [s.big,s.deep]
  unfold chart
  rw [abs_div,abs_mul,abs_of_pos s.dp,abs_of_pos (by positivity : 0 < 2*M)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hx s.dp.le,(div_le_iff₀ h).mp s.chart]

theorem interval (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hr : 2*|r| ≤ K) :
    lowerFlat (d.Dvec s i) (d.tiltRate s i) < r ∧ r < d.flat s i := by
  let v := d.Dvec s i
  let c := d.tiltRate s i
  have ⟨h₁,h₂⟩ := d.norm_axis s hi hin
  have hc : |c| ≤ 2*K := d.rate_bound s hi hin
  have h₀ : 0 < sq v := by change 0 < sq (d.Dvec s i); linarith
  have hsmall : |r| ≤ 1/100 := by linarith [s.tiny,s.kpos]
  have hsq : r^2 ≤ 1/100 := by nlinarith [(abs_le.mp hsmall).1,(abs_le.mp hsmall).2]
  have a : sq v * r^2 ≤ 2*(1/100) :=
    mul_le_mul (show sq v ≤ 2 from h₂.trans (by linarith [s.tiny])) hsq
      (sq_nonneg _) (by norm_num)
  have b : |c*r| ≤ 1*(1/100) := by
    rw [abs_mul]
    exact mul_le_mul (by linarith [s.tiny]) hsmall (abs_nonneg _) zero_le_one
  have z : 0 < ratio v c r := by
    unfold ratio C U B
    have hp := chart_pos v r
    field_simp
    linarith [(abs_le.mp b).1]
  rw [split_ratio h₀] at z
  rw [lt_div_iff₀ (chart_pos v r),zero_mul] at z
  have e := pos_of_mul_pos_left z h₀.le
  rcases (mul_pos_iff.mp e) with h | h
  · exact ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩
  · exfalso
    linarith [h.1,h.2,(flat_signs h₀ c).1,(flat_signs h₀ c).2]

theorem root_clear (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hp : d.Panel s i p)
    (hr : lowerFlat (d.Dvec s i) (d.tiltRate s i) < r) (hf : r < d.flat s i) :
    0 < Q M K (d.rotate s i r p) ∨
    ∃ w, |w - center n T i| ≤ 1/2 ∧ d.rotate s i r p = d.centerPt s i w := by
  have e := (d.panel_move s hi hin hp r).2.2
  obtain ⟨c,w,x,hc,_,hw,hx,rfl⟩ := hp
  rcases hc.eq_or_lt with eq | pos
  · subst c
    refine Or.inr ⟨w,hw,?_⟩
    have z : add (sm (1-0) (d.centerPt s i w)) (sm 0 x) = d.centerPt s i w := by
      ext <;> simp [add,sm]
    rw [z,d.pinned s]
  · left
    rw [e,interpolate_Q x _ c (d.hinge_q s i w)]
    have hq : 0 < Q M K x := by
      linarith [(abs_le.mp hx.2.2).1,s.big,s.deep,s.small]
    exact mul_pos (mul_pos pos hq) (stays_above (lt_of_lt_of_le one_pos
      (d.norm_axis s hi hin).1) hr hf)

theorem separated (hj : 1 ≤ j) (hji : j < i) (hin : (i:ℝ) ≤ n)
    (hp : d.Panel s i p) (hu : d.Panel s j u)
    (hr : -K ≤ 2*r) (stage : 2*|t| ≤ K ∨ r = d.flat s i)
    (hy : d.Y (d.rotate s i r p) = d.Y (d.rotate s j t u)) :
    1/(20*n) < d.X (d.rotate s i r p) - d.X (d.rotate s j t u) := by
  have hi : 1 ≤ i := by omega
  have hjn := (show (j:ℝ) ≤ i by exact_mod_cast hji.le).trans hin
  have ⟨hpi, hfi, _⟩ := d.panel_move s hi hin hp r
  have ⟨hpj, hfj, _⟩ := d.panel_move s hj hjn hu t
  rw [hy] at hpi hfi
  have ⟨hl,hu',hd⟩ := factor_order s.kpos.le (by linarith [s.tiny,s.kpos])
    (d.norm_axis s hi hin).1 (d.norm_axis s hi hin).2 (d.norm_axis s hj hjn).1
    (d.rate_bound s hi hin) (d.error s hi hin r) (d.error s hj hjn t) hr stage
  exact same_family (d.mount s) hj hji hin hpi hpj (by linarith [s.small,s.err])
    s.err s.weight s.kpos.le s.budget hl hu' hd hfi hfj

theorem flat_location (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hp : d.Panel s i p) :
    Q M K (d.rotate s i (d.flat s i) p) = 0 ∧
    d.Y (d.rotate s i (d.flat s i) p) < d.X (d.rotate s i (d.flat s i) p) := by
  have hn := d.norm_axis s hi hin
  have hm : 0 < M := by linarith [s.big,s.deep]
  have hI : 0 < (d.mount s).I i :=
    (intercept_bound s (show 1 ≤ (i:ℝ) by exact_mod_cast hi) hin (d.base_bound s)).1
  have hA := d.plate s hi hin
  have hA' : (d.mount s).A i ≤ 1 := by linarith [hA.A₁,s.tiny]
  constructor
  · rw [(d.panel_move s hi hin hp _).2.2,flat,ends_flat (lt_of_lt_of_le one_pos hn.1),mul_zero]
  obtain ⟨c,w,x,hc,hc',hw,hx,rfl⟩ := hp
  have ⟨hy,fg,_⟩ := d.core_move s hi hin hx (d.flat s i)
  have fl := d.flat_bound s hi hin
  have hq : M/2 ≤ Q M K x := by linarith [s.small,(abs_le.mp hx.2.2).1]
  have gg := mul_le_mul hq fl (by norm_num) (show 0 ≤ Q M K x by linarith)
  let z := d.rotate s i (d.flat s i) x
  have hu : d.Y z < d.X z := by
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hA.A₀
    have h₂ := mul_le_mul_of_nonneg_right hA' (npos s).le
    unfold Chain.F line at fg
    unfold z
    linarith [s.big,s.deep,(abs_le.mp hy).2]
  have hneg : w < 0 := by
    have b := (center_bounds (npos s) (Tlarge s) (show 1 ≤ (i:ℝ) by exact_mod_cast hi) hin).2
    linarith [(abs_le.mp hw).2,s.tall,s.big]
  have hw' : w < (d.mount s).F i w := by
    unfold Chain.F line
    linarith [mul_le_mul_of_nonpos_right hA' hneg.le]
  have ⟨e,f⟩ := d.mix (d.centerPt s i w) z c
  have ⟨e₁,f₁⟩ := d.hinge_gap s i w
  rw [e₁] at e
  rw [f₁] at f
  have mv := interpolate_turn _ _ x _ _ c (d.pinned s i (d.flat s i) w)
  change d.rotate s i _ _ = add _ (sm c z) at mv
  rw [mv,e,f]
  rcases hc.eq_or_lt with eq | gt
  · subst c
    simpa using hw'
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hw'.le (sub_nonneg.mpr hc'))
      (mul_lt_mul_of_pos_left hu gt)

theorem hinge_range (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (ht : |t-center n T i| ≤ 1/2) :
    t ≤ -T+1/2 ∧ |(d.mount s).F i t| ≤ 6*n := by
  have hn := nlarge s
  have h₁ : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have ⟨a,b⟩ := center_bounds (npos s) (Tlarge s) h₁ hin
  have ⟨u,v⟩ := abs_le.mp ht
  have hl : -2*T-1/2 ≤ t := by linarith
  have hu : t ≤ 0 := by linarith [s.tall]
  have ⟨hI,hI'⟩ := intercept_bound s h₁ hin (d.base_bound s)
  change 0 < (d.mount s).I i at hI
  change (d.mount s).I i ≤ 2*(i:ℝ) at hI'
  have h := (slope_bound s (d.base_bound s) hi hin).2
  change T*(d.mount s).A i ≤ (d.mount s).I i at h
  have q := d.plate s hi hin
  refine ⟨by linarith,?_⟩
  unfold Chain.F line
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl q.A₀,
    mul_le_mul_of_nonneg_left hu q.A₀, q.A₁,s.tiny]

def other := match d with
  | left => Side.right
  | right => Side.left

def oppositeChain (k : ℕ) : Set (ℝ × ℝ) :=
  {v | (v.2,v.1) ∈ (d.other.mount s).mounted k}

theorem mounting {l k : ℕ} (hi : 1 ≤ i) (hil : i ≤ l) (hl : (l:ℝ) ≤ n) (hk : (k:ℝ) ≤ n) :
    let c := d.mount s
    let R := c.front l (d.oppositeChain s k)
    (∀ v ∈ R, v.1 ≤ c.F i v.2) ∧ {v ∈ R | v.1 = c.F i v.2} = {v | c.onHinge i v} := by
  have hin := (Nat.cast_le.mpr hil).trans hl
  have hI : 0 < (d.mount s).I i :=
    (intercept_bound s (show 1 ≤ (i:ℝ) by exact_mod_cast hi) hin (d.base_bound s)).1
  have hA := d.plate s hi hin
  apply Chain.exposed _ hi hil hl
  rintro v ⟨j,hj,hjk,x,y⟩
  have ⟨a,b⟩ := d.other.hinge_range s hj ((Nat.cast_le.mpr hjk).trans hk) y
  exact (d.mount s).opposite hI.le hA.A₀ (by linarith [s.tiny,hA.A₁]) (nlarge s)
    s.tall a (by change v.2 = _ at x; rw [x]; exact b)

theorem core_input (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n)
    (he : 7*n*K ≤ E) (hp : d.plane i (L*i) K ((d.mount s).A i) p)
    (hy : |d.Y p| ≤ n) (hz : |p.z| ≤ E) :
    d.Core s i p ∧ |d.X p| ≤ 6*n := by
  have h := d.plate s hi hin
  have ht := h.tilt
  have hn := npos s
  have hx : |d.X p| ≤ 6*n := by
    have a : |alpha (L*i) K ((d.mount s).A i) * d.Y p| ≤ n := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul (show alpha (L*i) K ((d.mount s).A i) ≤ 1 by linarith [ht.2,s.tiny])
        hy (abs_nonneg _) zero_le_one).trans (by simp)
    have b : |L*(i:ℝ)*p.z| ≤ n := by
      rw [abs_mul,abs_of_nonneg h.a₀]
      have e : E ≤ M := by linarith [s.err,s.small]
      apply (mul_le_mul (show L*(i:ℝ) ≤ K by linarith [h.a₁,s.kpos])
        (hz.trans e) (abs_nonneg _) h.pos.le).trans
      linarith [s.move,mul_nonneg h.pos.le (s.err.trans e)]
    cases d <;> simp only [X,Y,plane,leftPlane,rightPlane] at * <;> rw [abs_le] <;>
      constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,
        (abs_le.mp b).2,Nat.cast_nonneg (α := ℝ) i]
  refine ⟨⟨hp,hy,?_⟩,hx⟩
  have e : |p.x-p.y| ≤ 7*n := by
    cases d <;> simp only [X,Y] at hx hy <;> rw [abs_le] <;>
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
        (abs_le.mp hy).1,(abs_le.mp hy).2]
  have g : |K*(p.x-p.y)| ≤ E := by
    rw [abs_mul,abs_of_pos s.kpos]
    linarith [mul_le_mul_of_nonneg_left e s.kpos.le]
  unfold Q
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

end Side
end SaddleKin
