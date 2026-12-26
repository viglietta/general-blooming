import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace SupportGuard

variable {s c a b u v w x y z h H i j k l R W D E ε η : ℝ}

def delta (s c a b : ℝ) := s*a + (1-c)*b

theorem defect (circle : s^2+c^2 = 1) (hc : 0 ≤ c) :
    0 ≤ 1-c ∧ 1-c ≤ s^2 := by
  have hu : c ≤ 1 := by nlinarith [sq_nonneg s]
  exact ⟨sub_nonneg.mpr hu,by nlinarith [mul_nonneg hc (sub_nonneg.mpr hu)]⟩

theorem quadratic {t : ℝ} (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ t)
    (hb : |b| ≤ R) : |(1-c)*b| ≤ t*(t*R) := by
  obtain ⟨l,u⟩ := defect circle hc
  have p := (abs_nonneg s).trans hs
  have q := (abs_nonneg b).trans hb
  rw [abs_mul,abs_of_nonneg l,← mul_assoc]
  apply mul_le_mul _ hb (abs_nonneg _) (mul_nonneg p p)
  exact u.trans (by rw [← sq_abs,sq]; exact mul_le_mul hs hs (abs_nonneg _) p)

theorem own_error {t : ℝ} (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ t)
    (ha : |a-x| ≤ 1/200) (hb : |b| ≤ R) (scale : t*R ≤ 1/200) :
    |delta s c a b - s*x| ≤ t/100 := by
  have p := (abs_nonneg s).trans hs
  have e : |s*(a-x)| ≤ t*(1/200) := by
    rw [abs_mul]
    exact mul_le_mul hs ha (abs_nonneg _) p
  have f := (quadratic circle hc hs hb).trans (mul_le_mul_of_nonneg_left scale p)
  unfold delta
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f]

theorem step_bound {t : ℝ} (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ t)
    (ha : |a| ≤ D-1) (hb : |b| ≤ R) (scale : t*R ≤ 1) :
    |delta s c a b| ≤ D*t := by
  have p := (abs_nonneg s).trans hs
  have e : |s*a| ≤ t*(D-1) := by
    rw [abs_mul]
    exact mul_le_mul hs ha (abs_nonneg _) p
  have f := (quadratic circle hc hs hb).trans (mul_le_mul_of_nonneg_left scale p)
  exact (abs_add_le _ _).trans (by linarith only [e,f])

structure Scales (D : ℝ) (T : ℕ → ℝ) : Prop where
  lever : 1 ≤ D
  pos : ∀ m, 0 < T m
  grow : ∀ m, 1000*D*T m ≤ T (m+1)

variable {T : ℕ → ℝ} {m : ℕ}

theorem geometric (hD : 1 ≤ D) (hx : 0 < x) :
    Scales D (fun n => x*(1000*D)^n) := by
  refine ⟨hD,fun n => ?_,fun n => ?_⟩
  · have := zero_lt_one.trans_le hD
    positivity
  · rw [pow_succ]
    exact le_of_eq (by ring)

theorem Scales.accumulate (S : Scales D T) {f : ℕ → ℝ}
    (h : ∀ n < m, |f n| ≤ D*T n) :
    |∑ n ∈ Finset.range m, f n| ≤ T m/100 := by
  induction m with
  | zero => simpa using (show 0 ≤ T 0/100 by linarith [S.pos 0])
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    have prev := ih (fun n hn => h n (Nat.lt_succ_of_lt hn))
    have bound := mul_le_mul_of_nonneg_right S.lever (S.pos m).le
    linarith only [prev,bound,S.grow m,h m (Nat.lt_succ_self _),S.pos m]

theorem Scales.rotations (S : Scales D T) {sn cs fst snd : ℕ → ℝ}
    (h : ∀ n < m, (sn n)^2 + (cs n)^2 = 1 ∧ 0 ≤ cs n ∧ |sn n| ≤ T n ∧
      |fst n| ≤ D-1 ∧ |snd n| ≤ R ∧ T n * R ≤ 1) :
    |∑ n ∈ Finset.range m, delta (sn n) (cs n) (fst n) (snd n)| ≤ T m/100 := by
  apply S.accumulate
  intro n hn
  obtain ⟨e,c,s,a,b,k⟩ := h n hn
  exact step_bound e c s a b k

theorem divider_lever {q : ℝ} (hq : |q| ≤ 1)
    (hn : |q-1| * |a-i| ≤ 1/1000) (site : |x-i| ≤ 1/1000)
    (slope : |l*y| ≤ 1/1000) :
    |q*(a-x+l*y) - (a-i)| ≤ 1/200 := by
  have e : |(q-1)*(a-i)| ≤ 1/1000 := by rwa [abs_mul]
  have f : |q*(x-i)| ≤ 1/1000 := by
    rw [abs_mul]
    exact (mul_le_mul hq site (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have g : |q*(l*y)| ≤ 1/1000 := by
    rw [abs_mul]
    exact (mul_le_mul hq slope (abs_nonneg _) zero_le_one).trans (one_mul _).le
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f,abs_le.mp g]

theorem bias_bound {t : ℝ} (hk : |k| ≤ D) (hl : |l| ≤ D)
    (hx : |x| ≤ 6*H) (hy : |y| ≤ H) (hz : |z| ≤ 2*E)
    (hb : 7*D*H + 2*E ≤ t/100) : |k*x + l*y + z| ≤ t/100 := by
  have hd := (abs_nonneg _).trans hk
  have e := mul_le_mul hk hx (abs_nonneg _) hd
  have f := mul_le_mul hl hy (abs_nonneg _) hd
  rw [← abs_mul] at e f
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f,abs_le.mp hz,hb]

structure Sample where
  ideal : ℝ
  first : ℝ
  second : ℝ
  prior : ℕ → ℝ
  reference : ℕ → ℝ
  bias : ℝ
  refBias : ℝ

namespace Sample

variable (P : Sample)

def moving (m : ℕ) (t s c : ℝ) :=
  t/40 + delta s c P.first P.second + (∑ n ∈ Finset.range m, P.prior n) + P.bias

def fixed (m : ℕ) (t : ℝ) :=
  -(t/40) + (∑ n ∈ Finset.range m, P.reference n) + P.refBias

structure Good (P : Sample) (D R : ℝ) (T : ℕ → ℝ) (m : ℕ) : Prop where
  lever : |P.first-P.ideal| ≤ 1/200
  radial : |P.second| ≤ R
  prior : ∀ n < m, |P.prior n| ≤ D*T n
  reference : ∀ n < m, |P.reference n| ≤ D*T n
  bias : |P.bias| ≤ T m/100
  refBias : |P.refBias| ≤ T m/100

theorem clearance (S : Scales D T) (g : P.Good D R T m) (circle : s^2 + c^2 = 1)
    (hc : 0 ≤ c) (hs : |s| = T m) (scale : T m * R ≤ 1/200)
    (direction : s*P.ideal ≤ -(9*T m/10)) :
    P.moving m (T m) s c + T m/8 < -(T m/4) ∧
    -(T m/4) + T m/8 < P.fixed m (T m) := by
  have e := own_error circle hc hs.le g.lever g.radial scale
  unfold moving fixed
  constructor
  · linarith only [direction,abs_le.mp e,abs_le.mp (S.accumulate g.prior),
      abs_le.mp g.bias,S.pos m]
  · linarith only [abs_le.mp (S.accumulate g.reference),abs_le.mp g.refBias,S.pos m]

end Sample

variable {p : Bool → Sample}

theorem signed_contact (S : Scales D T) (g : ∀ b, (p b).Good D R T m)
    (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| = T m)
    (scale : T m * R ≤ 1/200)
    (left : (p false).ideal ≤ -(9/10)) (right : 9/10 ≤ (p true).ideal) :
    ∃ b, (p b).moving m (T m) s c + T m/8 < -(T m/4) ∧
      -(T m/4) + T m/8 < (p b).fixed m (T m) := by
  rcases le_total 0 s with h|h
  · refine ⟨false,(p false).clearance S (g false) circle hc hs scale ?_⟩
    rw [abs_of_nonneg h] at hs
    linarith only [mul_le_mul_of_nonneg_left left h,hs]
  · refine ⟨true,(p true).clearance S (g true) circle hc hs scale ?_⟩
    rw [abs_of_nonpos h] at hs
    linarith only [mul_le_mul_of_nonpos_left right h,hs]

theorem divider_strict (S : Scales D T) (g : ∀ b, (p b).Good D R T m)
    (circle : s^2+c^2 = 1) (hc : 0 ≤ c) (hs : |s| ≤ T m)
    (scale : T m * R ≤ 1/200)
    (left : (p false).ideal ≤ -(9/10)) (right : 9/10 ≤ (p true).ideal)
    (free : ∀ b, (p b).moving m (T m) s c < -(T m/4) →
      -(T m/4) < (p b).fixed m (T m) → False) : |s| < T m := by
  rcases hs.eq_or_lt with eq|lt
  · obtain ⟨b,a,d⟩ := signed_contact S g circle hc eq scale left right
    exact (free b (by linarith only [a,S.pos m]) (by linarith only [d,S.pos m])).elim
  · exact lt

theorem tangent_clearance {α β e : ℝ}
    (lo : h + l*(y-j) + ε/2 ≤ z) (hi : w ≤ h - k*(u-i) - ε/2)
    (dx : |u-i-a| ≤ 3*H + W*(b+e)) (dy : |y-j-c| ≤ 3*H + W*(b+e))
    (hk : |k| ≤ D) (hl : |l| ≤ D) (small : D*W ≤ 1/100)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hE : e ≤ E)
    (up : 99/100 ≤ α) (down : β ≤ 2) (budget : η + 6*D*H + 3*E < ε) :
    η + 9*b/10 < (z-k*a+α*b) - (w+l*c+β*e) := by
  have aux {q v : ℝ} (hq : |q| ≤ D) (hv : |v| ≤ 3*H + W*(b+e)) :
      -(3*D*H+(b+e)/100) ≤ q*v := by
    have g := mul_le_mul hq hv (abs_nonneg v) ((abs_nonneg _).trans hq)
    rw [← abs_mul] at g
    linarith only [neg_le_abs (q*v),g,mul_le_mul_of_nonneg_right small (add_nonneg hb he)]
  linarith only [lo,hi,aux hk dx,aux hl dy,mul_le_mul_of_nonneg_right up hb,
    mul_le_mul_of_nonneg_right down he,hb,he,hE,budget]

#print axioms SupportGuard.divider_lever
#print axioms SupportGuard.bias_bound
#print axioms SupportGuard.signed_contact
#print axioms SupportGuard.divider_strict
#print axioms SupportGuard.tangent_clearance
#print axioms SupportGuard.own_error
#print axioms SupportGuard.Scales.rotations
end SupportGuard
