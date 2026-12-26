import KinematicFlat
import KinematicRoot

noncomputable section
namespace SaddleKin

variable {n T M E K : ℝ}

structure Projected (n M E Y y q : ℝ) : Prop where
  data : ∃ c h t q₀ : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ |h-Y| ≤ 1/2 ∧ |t| ≤ 2*n ∧
    |q₀-M| ≤ 2*E ∧ y = (1-c)*h + c*t ∧ q = c*q₀

theorem interpolate_turn (d H p p₀ : V) (r c : ℝ) (hf : turn d H r p₀ = p₀) :
    turn d H r (add (sm (1-c) p₀) (sm c p)) =
      add (sm (1-c) p₀) (sm c (turn d H r p)) := by
  have g : turn d H r (add (sm (1-c) p₀) (sm c p)) =
      add (sm (1-c) (turn d H r p₀)) (sm c (turn d H r p)) := by
    ext <;> simp only [turn, transform, sm, add, sub, cross] <;> ring
  rw [hf] at g
  exact g

theorem interpolate_Q (p p₀ : V) (c : ℝ) (hq : Q M K p₀ = 0) :
    Q M K (add (sm (1-c) p₀) (sm c p)) = c*Q M K p := by
  unfold Q add sm at *
  linarith [congrArg ((1-c) * ·) hq]

theorem projected_bounds {Y y q : ℝ} (p : Projected n M E Y y q)
    (hn : 1 ≤ n) (hY : Y ≤ -2*n) (hm : 2*E ≤ M) (he : 0 ≤ E) :
    Y-1/2 ≤ y ∧ 0 ≤ q ∧ q ≤ 2*M ∧
      ∃ c : ℝ, c ≤ 1 ∧ |y-(1-c)*Y| ≤ 2*n ∧ |q-c*M| ≤ 2*E := by
  obtain ⟨c,h,t,u,hc,hc',hh,ht,hu,rfl,rfl⟩ := p.data
  have ⟨h₁,h₂⟩ := abs_le.mp hh
  have ⟨t₁,t₂⟩ := abs_le.mp ht
  have ⟨u₁,u₂⟩ := abs_le.mp hu
  have hd := sub_nonneg.mpr hc'
  refine ⟨?_, mul_nonneg hc (by linarith), ?_, c,hc',?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h₁ hd, mul_le_mul_of_nonneg_left t₁ hc,
      mul_le_mul_of_nonneg_left hY hc]
  · nlinarith [mul_le_mul_of_nonneg_left u₂ hc, mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ M+2*E by linarith)]
  · rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hd,
      mul_le_mul_of_nonneg_left h₂ hd, mul_le_mul_of_nonneg_left t₁ hc,
      mul_le_mul_of_nonneg_left t₂ hc, mul_le_mul_of_nonneg_left hn hd]
  · rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left u₁ hc,
      mul_le_mul_of_nonneg_left u₂ hc, mul_le_mul_of_nonneg_right hc' he]

theorem heights_ordered {Yi Yj y qi qj : ℝ}
    (pi : Projected n M E Yi y qi) (pj : Projected n M E Yj y qj)
    (hn : 1 ≤ n) (ht : 2*n < T) (hy : Yi ≤ Yj) (hj : Yj ≤ -T)
    (hm : 2*E ≤ M) (he : 0 ≤ E) (hsc : 4*n*M ≤ 3*E*T) :
    Yj-1/2 ≤ y ∧ 0 ≤ qi ∧ qi ≤ 2*M ∧ 0 ≤ qj ∧ qj ≤ 2*M ∧ qj-7*E ≤ qi := by
  have ⟨_, hi₀, hi₁, ci, ci₁, yi, ei⟩ := projected_bounds pi hn (by linarith) hm he
  have ⟨hb, hj₀, hj₁, cj, _, yj, ej⟩ := projected_bounds pj hn (by linarith) hm he
  have hp : 0 ≤ M := by linarith
  have e : (cj-ci)*(-Yj) ≤ 4*n := by
    nlinarith [(abs_le.mp yi).2, (abs_le.mp yj).1,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ci₁)]
  have f : (cj-ci)*M ≤ 3*E := by
    apply le_of_mul_le_mul_right _ (show 0 < -Yj by linarith)
    linarith [mul_le_mul_of_nonneg_right e hp, mul_le_mul_of_nonneg_left hj he]
  refine ⟨hb,hi₀,hi₁,hj₀,hj₁,?_⟩
  linarith [(abs_le.mp ei).1,(abs_le.mp ej).2]

theorem gap_loss {qi qj fi fj : ℝ} (_hi : 0 ≤ qi) (hi' : qi ≤ 2*M) (hj : 0 ≤ qj)
    (hj' : qj ≤ 2*M) (hK : 0 ≤ K) (hE : 0 ≤ E) (hQ : qj-7*E ≤ qi)
    (hl : -30*K ≤ fi) (hu : fi ≤ 2) (hd : fj-50*K ≤ fi) :
    -(20*E) - 200*K*M ≤ qi*fi - qj*fj := by
  have h₁ := mul_le_mul_of_nonneg_left hd hj
  have h₂ := mul_le_mul_of_nonneg_left hj' hK
  rcases le_total qj qi with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hi' hK, mul_nonneg hK hj ]
  · nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h), mul_nonneg hK hj]

theorem same_family (s : Chain n T) {i j : ℕ} {qi qj fi fj y xi xj : ℝ}
    (hj : 1 ≤ j) (hji : j < i) (hin : (i:ℝ) ≤ n)
    (pi : Projected n M E (center n T i) y qi)
    (pj : Projected n M E (center n T j) y qj)
    (hm : 2*E ≤ M) (he : 0 ≤ E) (hsc : 4*n*M ≤ 3*E*T)
    (hK : 0 ≤ K) (hbudget : 20*E + 200*K*M ≤ 1/(20*n))
    (hl : -30*K ≤ fi) (hu : fi ≤ 2) (hd : fj-50*K ≤ fi)
    (hiX : xi - s.F i y = qi*fi) (hjX : xj - s.F j y = qj*fj) :
    1/(20*n) < xi - xj := by
  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hle : (j:ℝ) ≤ i := by exact_mod_cast hji.le
  have hY := (center_bounds s.npos s.large hj₁ (hle.trans hin)).2
  have hn := s.npos
  have ht := s.large
  have hY' : center n T i ≤ center n T j := by
    apply le_of_mul_le_mul_right _ hn
    rw [center_mul hn, center_mul hn]
    nlinarith
  have ⟨hy, ai, bi, aj, bj, eq⟩ := heights_ordered pi pj (by linarith) ht hY' hY hm he hsc
  have hg := s.ahead hj hji hin hy
  have e := gap_loss ai bi aj bj hK he eq hl hu hd
  have hmargin : margin n = 2*(1/(20*n)) := by unfold margin; ring
  linarith

theorem motion_circle (d : V) (r : ℝ) : C d r ^ 2 + sq d * U d r ^ 2 = 1 := by
  unfold C
  linarith [congrArg (sq d * ·) (circle d r)]

theorem motion_bounds {d : V} (hd : 1 ≤ sq d) (r : ℝ) :
    |U d r| ≤ 1 ∧ |C d r| ≤ 1 := by
  have h := motion_circle d r
  have g := mul_le_mul_of_nonneg_right hd (sq_nonneg (U d r))
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (C d r), sq_nonneg (U d r)]

theorem motion_chart (d : V) (r : ℝ) : |U d r| ≤ 2 * |r| := by
  unfold U
  rw [abs_div, abs_of_pos (chart_pos d r), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (chart_pos d r)]
  nlinarith [mul_nonneg (abs_nonneg r) (mul_nonneg (sq_nn d) (sq_nonneg r))]

theorem motion_flat {d : V} {c : ℝ} (hd : 1 ≤ sq d) (hd' : sq d ≤ 1+K)
    (hK : 4*K ≤ 1) (hc : |c| ≤ 2*K) :
    1 - 2*K ≤ U d (firstFlat d c) := by
  have hp : 0 < sq d := by linarith
  let r := firstFlat d c
  have h := motion_circle d r
  have ht : C d r + c*U d r = 0 := ends_flat hp c
  have h₀ : 0 < U d r := div_pos (mul_pos (by norm_num) (flat_signs hp c).2) (chart_pos _ _)
  have h₁ := (abs_le.mp (motion_bounds hd r).1).2
  have e : c^2 + sq d ≤ 1 + 2*K := by
    nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2, abs_nonneg c]
  rw [eq_neg_of_add_eq_zero_left ht] at h
  have g : 1 ≤ (1+2*K)*U d r := by
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (U d r)),
      mul_le_mul_of_nonneg_left (show U d r ^ 2 ≤ U d r by nlinarith)
        (show 0 ≤ 1+2*K by linarith [abs_nonneg c])]
  change 1-2*K ≤ U d r
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K by linarith [abs_nonneg c])]

theorem factor_error {d : V} {offset gain₀ : ℝ} (hd : 1 ≤ sq d)
    (h₀ : |offset| ≤ 10*K) (h₁ : |gain₀-1| ≤ 10*K) (r : ℝ) :
    |offset*C d r + gain₀*U d r - U d r| ≤ 20*K := by
  have ⟨u,c⟩ := motion_bounds hd r
  rw [show offset*C d r + gain₀*U d r - U d r =
      offset*C d r + (gain₀-1)*U d r by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left c (abs_nonneg offset),
    mul_le_mul_of_nonneg_left u (abs_nonneg (gain₀-1))]

theorem factor_order {di dj : V} {ci ri rj fi fj : ℝ}
    (hk : 0 ≤ K) (hsmall : 20*K ≤ 1)
    (hi : 1 ≤ sq di) (hi' : sq di ≤ 1+K) (hj : 1 ≤ sq dj)
    (hc : |ci| ≤ 2*K)
    (ei : |fi - U di ri| ≤ 20*K) (ej : |fj - U dj rj| ≤ 20*K)
    (hri : -K ≤ 2*ri)
    (stage : 2*|rj| ≤ K ∨ ri = firstFlat di ci) :
    -30*K ≤ fi ∧ fi ≤ 2 ∧ fj-50*K ≤ fi := by
  have h₁ := (abs_le.mp ei).1
  have h₂ := (abs_le.mp ej).2
  have hu : -K ≤ U di ri := by
    unfold U
    rw [le_div_iff₀ (chart_pos di ri)]
    nlinarith [mul_nonneg hk (mul_nonneg (sq_nn di) (sq_nonneg ri))]
  refine ⟨by linarith, by linarith [(abs_le.mp ei).2,
    (abs_le.mp (motion_bounds hi ri).1).2], ?_⟩
  rcases stage with e | e
  · linarith [(abs_le.mp ((motion_chart dj rj).trans e)).2]
  · rw [e] at h₁
    linarith [motion_flat hi hi' (by linarith) hc, (abs_le.mp (motion_bounds hj rj).1).2]

end SaddleKin
