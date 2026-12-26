import KinematicSeparation
import KinematicHull

noncomputable section
namespace SaddleKin

structure Scale (n T M E K L δ : ℝ) : Prop where
  big : 1000000 ≤ n
  tall : 7*n ≤ T
  deep : 20*n ≤ M
  err : 0 ≤ E
  small : 4*E ≤ M
  kpos : 0 < K
  tiny : 100*K ≤ 1
  lp : 0 < L
  dp : 0 < δ
  lc : L*n ≤ K/100
  sl : 2*n/T ≤ K/100
  iq : L*M ≤ 1/100
  chart : 5*δ/M ≤ K
  move : 24*M*K ≤ n
  weight : 4*n*M ≤ 3*E*T
  budget : 20*E + 200*K*M ≤ 1/(20*n)

theorem powers {n : ℝ} (hn : 1000000 ≤ n) :
    Scale n (n^40) (n^3) (1/n^6) (1/n^10) (2/n^20) (1/n^24) := by
  have h : 0 < n := by linarith
  have hp (k : ℕ) (hk : 1 ≤ k) : 1000000 ≤ n^k :=
    hn.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ n by linarith) hk)
  have hg (k l : ℕ) (hkl : k < l) : 1000000*n^k ≤ n^l := by
    have h₁ := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^k by positivity)
    rw [mul_comm n, ← pow_succ] at h₁
    exact h₁.trans (pow_le_pow_right₀ (by linarith) hkl)
  constructor
  · exact hn
  · linarith [hg 1 40 (by decide)]
  · linarith [hg 1 3 (by decide)]
  · positivity
  · field_simp
    linarith [hp 9 (by decide)]
  · positivity
  · field_simp
    linarith [hp 10 (by decide)]
  · positivity
  · positivity
  · field_simp
    linarith [hp 9 (by decide)]
  · field_simp
    linarith [hp 29 (by decide)]
  · field_simp
    linarith [hp 17 (by decide)]
  · field_simp
    linarith [hp 17 (by decide)]
  · field_simp
    linarith [hp 8 (by decide)]
  · field_simp
    linarith [hp 30 (by decide)]
  · field_simp
    linarith [hp 6 (by decide), hg 1 6 (by decide)]

variable {n T M E K L δ : ℝ} (s : Scale n T M E K L δ)
include s

theorem nlarge : 1 ≤ n := by linarith [s.big]
theorem npos : 0 < n := by linarith [s.big]
theorem Tlarge : 2*n < T := by linarith [s.big, s.tall]

theorem index_bound {i : ℝ} (hi : 0 ≤ i) (hin : i ≤ n) :
    0 ≤ L*i ∧ L*i ≤ K/100 ∧ 99/100 ≤ D (L*i) K ∧ D (L*i) K ≤ 1 := by
  have ha := mul_nonneg s.lp.le hi
  have hb := (mul_le_mul_of_nonneg_left hin s.lp.le).trans s.lc
  unfold D
  refine ⟨ha,hb,?_,?_⟩ <;> nlinarith [mul_nonneg ha s.kpos.le,
      mul_le_mul_of_nonneg_left s.tiny ha, s.tiny]

theorem index_pos {i : ℝ} (hi : 0 ≤ i) (hin : i ≤ n) :
    0 < D (L*i) K := by linarith [(index_bound s hi hin).2.2.1]

theorem intercept_bound {i m : ℝ} (hi : 1 ≤ i) (hin : i ≤ n) (hm : |m| ≤ M) :
    0 < chartI L m K i ∧ chartI L m K i ≤ 2*i := by
  have h := (index_bound s (by linarith : 0 ≤ i) hin).2.2.1
  have h' := index_pos s (by linarith : 0 ≤ i) hin
  have hb := abs_le.mp hm
  have hu := (mul_le_mul_of_nonneg_left hb.2 s.lp.le).trans s.iq
  have hl : -(1/100) ≤ L*m := by linarith [mul_le_mul_of_nonneg_left hb.1 s.lp.le,s.iq]
  unfold chartI intercept
  rw [lt_div_iff₀ h',div_le_iff₀ h']
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ i),
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ i),
    mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ i)]

def slopes (n T : ℝ) (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => slopes n T I (k+1) + (I (k+2)-I (k+1)) / stop n T ((k:ℝ)+1)

def chain (s : Scale n T M E K L δ) (m : ℝ) (hm : |m| ≤ M) : Chain n T where
  I := fun k => chartI L m K k
  A := slopes n T (fun k => chartI L m K k)
  npos := npos s
  large := Tlarge s
  incr := by
    intro k _ hkn
    push_cast
    have h := index_bound s (Nat.cast_nonneg k) (by linarith)
    have h' := index_bound s (by positivity : 0 ≤ (k:ℝ)+1) hkn
    apply intercept_spacing (by linarith [h.2.2.1]) h.2.2.2 (by linarith [h'.2.2.1]) h'.2.2.2
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hm).1 s.lp.le, s.iq]
  rule := by
    rintro (_|k) hk _
    · omega
    · rw [slopes,add_sub_cancel_left]
      push_cast
      rw [show (k:ℝ)+1+1 = k+2 by ring]

theorem slope_bound {m : ℝ} (hm : |m| ≤ M) {k : ℕ} (hk : 1 ≤ k) (hkn : (k:ℝ) ≤ n) :
    let c := chain s m hm
    0 ≤ c.A k ∧ T * c.A k ≤ c.I k := by
  let c := chain s m hm
  change 0 ≤ c.A k ∧ T * c.A k ≤ c.I k
  induction k, hk using Nat.le_induction with
  | base =>
    have hn := nlarge s
    have hi := (intercept_bound s (le_refl (1:ℝ)) hn hm).1
    change 0 ≤ (0:ℝ) ∧ T * 0 ≤ chartI L m K (↑(1:ℕ))
    simpa using hi.le
  | succ k hk ih =>
    push_cast at hkn
    have ⟨ha,hb⟩ := ih (by linarith)
    have h := c.incr k hk hkn
    have eq := c.rule k hk hkn
    have ht : 0 < T := by linarith [s.big,s.tall]
    have hst : T ≤ stop n T k := by
      have hn := npos s
      unfold stop
      nlinarith [mul_nonneg ht.le (show 0 ≤ (k:ℝ)/n by positivity)]
    have hd : 0 ≤ c.A (k+1) - c.A k := by
      rw [eq]
      exact div_nonneg (by linarith) (by linarith)
    have e := (eq_div_iff (show stop n T k ≠ 0 by linarith)).mp eq
    constructor <;> linarith [mul_le_mul_of_nonneg_left hst hd]

theorem slope_small {m : ℝ} (hm : |m| ≤ M) {k : ℕ} (hk : 1 ≤ k) (hkn : (k:ℝ) ≤ n) :
    let c := chain s m hm
    0 ≤ c.A k ∧ c.A k ≤ K/100 := by
  have ⟨h,h'⟩ := slope_bound s hm hk hkn
  have ht : 0 < T := by linarith [s.big,s.tall]
  have hb := (intercept_bound s (by exact_mod_cast hk : (1:ℝ) ≤ k) hkn hm).2
  change (chain s m hm).I k ≤ 2*(k:ℝ) at hb
  exact ⟨h,le_trans ((le_div_iff₀ ht).mpr (by linarith)) s.sl⟩

end SaddleKin
