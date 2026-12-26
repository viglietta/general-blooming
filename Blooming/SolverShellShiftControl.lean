import DividerSpineDisk

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open SaddleKin SaddleMount Front
set_option maxHeartbeats 500000

inductive Window where
  | whole
  | small
  | finish
  | release

namespace Window
variable {r q : ℝ} {d : Side} {R : Rail r}

def low (r : ℝ) : Window → ℝ
  | .release => five r
  | _ => -(r^10)/2

def high (r a c q u b : ℝ) : Window → ℝ
  | .small => r^10-2*q
  | .finish => -((1-a*b+c*u)^2)
  | _ => 1-a*b+c*u

def Admits (d : Side) (R : Rail r) (q : ℝ) (w : Window) :=
  low r w ≤ q ∧ 0 ≤ high r (sq (axis d R)) (rate d R) q (U (axis d R) q) (B (axis d R) q) w

theorem five_small (H : Sound d R) : 2*|five r| ≤ r^10 :=
  small_five H.toSmall

theorem lo (H : Sound d R) (w : Window) : 2*|low r w| ≤ r^10 := by
  have p := pow_pos H.pos 10
  have e : 2*|-(r^10)/2| ≤ r^10 := by
    rw [abs_div,abs_neg,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  cases w
  · exact e
  · exact e
  · exact e
  exact five_small H

theorem nonneg_iff (H : Sound d R) (w : Window) (h : low r w ≤ q) :
    0 ≤ ratio (axis d R) (rate d R) q ↔ q ≤ Front.flat d R := by
  have u := (H.interval (lo H w)).1.trans_le h
  have a := one_pos.trans_le H.norm.1
  rw [Front.flat,split_ratio a,le_div_iff₀ (chart_pos _ _),zero_mul,
    mul_nonneg_iff_of_pos_right a,mul_nonneg_iff_of_pos_left (sub_pos.mpr u),sub_nonneg]

theorem whole_iff (H : Sound d R) : Admits d R q .whole ↔ -(r^10) ≤ 2*q ∧ q ≤ Front.flat d R := by
  change -(r^10)/2 ≤ q ∧ 0 ≤ ratio (axis d R) (rate d R) q ↔ _
  have t : -(r^10)/2 ≤ q ↔ -(r^10) ≤ 2*q := by constructor <;> intro h <;> linarith
  constructor
  · exact fun h => ⟨t.mp h.1,(nonneg_iff H .whole h.1).mp h.2⟩
  exact fun h => ⟨t.mpr h.1,(nonneg_iff H .whole (t.mpr h.1)).mpr h.2⟩

theorem small_iff : Admits d R q .small ↔ 2*|q| ≤ r^10 := by
  change -(r^10)/2 ≤ q ∧ 0 ≤ r^10-2*q ↔ _
  rw [mul_comm 2 |q|,← le_div_iff₀ (by norm_num : (0:ℝ) < 2),abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem release_iff (H : Sound d R) : Admits d R q .release ↔ five r ≤ q ∧ q ≤ Front.flat d R := by
  constructor
  · exact fun h => ⟨h.1,(nonneg_iff H .release h.1).mp h.2⟩
  exact fun h => ⟨h.1,(nonneg_iff H .release h.1).mpr h.2⟩

theorem finish_iff (H : Sound d R) : Admits d R q .finish ↔ q = Front.flat d R := by
  have a := one_pos.trans_le H.norm.1
  change low r .finish ≤ q ∧ 0 ≤ -(ratio (axis d R) (rate d R) q)^2 ↔ _
  constructor
  · rintro ⟨l,h⟩
    have e : ratio (axis d R) (rate d R) q = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp h) (sq_nonneg _))
    have u := (nonneg_iff H .finish l).mp e.ge
    exact u.eq_or_lt.resolve_right (fun v =>
      (stays_above a ((H.interval (lo H .finish)).1.trans_le l) v).ne' e)
  rintro rfl
  exact ⟨(H.interval (lo H .finish)).2.le,by rw [Front.flat,ends_flat a]; norm_num⟩

theorem lower (H : Sound d R) {w : Window} (h : Admits d R q w) : -(r^10) ≤ 2*q := by
  linarith only [h.1,lo H w,neg_le_abs (low r w)]

theorem upper (H : Sound d R) {w : Window} (h : Admits d R q w) : q ≤ Front.flat d R := by
  cases w
  · exact ((whole_iff H).mp h).2
  · exact (H.interval (small_iff.mp h)).2.le
  · exact ((finish_iff H).mp h).le
  exact ((release_iff H).mp h).2

theorem allows (H : Sound d R) {w : Window} (h : Admits d R q w) : Allows d R q :=
  ⟨(H.interval (lo H w)).1.trans_le h.1,upper H h⟩

theorem bound (H : Sound d R) {w : Window} (h : Admits d R q w) : |q| ≤ 3 := by
  have K := Bridge.scale H.toSmall
  have c := (abs_le.mp H.rate_bound)
  have a := H.norm
  have t : (rate d R)^2 ≤ (1:ℝ)^2 := by
    rw [sq_le_sq,abs_one]
    linarith only [H.rate_bound,K.tiny]
  have u : Real.sqrt ((rate d R)^2 + sq (axis d R)) ≤ 2 := by
    have p : 0 ≤ (rate d R)^2 + sq (axis d R) := add_nonneg (sq_nonneg _) (sq_nn _)
    nlinarith only [Real.sq_sqrt p,t,a.2,K.tiny]
  rw [abs_le]
  refine ⟨by linarith only [lower H h,K.tiny],(upper H h).trans ?_⟩
  unfold Front.flat firstFlat
  rw [div_le_iff₀ (one_pos.trans_le a.1)]
  linarith only [u,c.2,a.1,K.tiny]

theorem high_bound (H : Sound d R) (w : Window) (a : |q| ≤ 3) :
    high r (sq (axis d R)) (rate d R) q (U (axis d R) q) (B (axis d R) q) w ≤ 16 := by
  have K := Bridge.scale H.toSmall
  have t := motion_bounds H.norm.1 q
  have y : |rate d R| ≤ 1 := by linarith only [H.rate_bound,K.tiny]
  have p : rate d R*U (axis d R) q ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul y t.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : ratio (axis d R) (rate d R) q ≤ 16 := by
    unfold ratio
    linarith only [(abs_le.mp t.2).2,p]
  cases w
  · exact e
  · unfold high
    linarith only [K.tiny,(abs_le.mp a).1]
  · exact (neg_nonpos.mpr (sq_nonneg _)).trans (by norm_num)
  exact e

#print axioms whole_iff
#print axioms finish_iff
#print axioms bound
end Window
end FreeNet.Distributed.Twelve.ShellScale.Local
