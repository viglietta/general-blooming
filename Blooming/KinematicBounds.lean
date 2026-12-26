import KinematicScale

noncomputable section
namespace SaddleKin

structure Plate (K a A : ℝ) : Prop where
  pos : 0 < K
  small : 100*K ≤ 1
  a₀ : 0 ≤ a
  a₁ : a ≤ K/100
  A₀ : 0 ≤ A
  A₁ : A ≤ K/100

theorem mounted_plate {n T M E K L δ m : ℝ} (s : Scale n T M E K L δ)
    (hm : |m| ≤ M) {k : ℕ} (hk : 1 ≤ k) (hkn : (k:ℝ) ≤ n) :
    Plate K (L*k) ((chain s m hm).A k) := by
  have ⟨a,b,_⟩ := index_bound s (Nat.cast_nonneg k) hkn
  have ⟨u,v⟩ := slope_small s hm hk hkn
  exact ⟨s.kpos,s.tiny,a,b,u,v⟩

namespace Plate
variable {K a A : ℝ} (s : Plate K a A)
include s

theorem denom : 99/100 ≤ D a K ∧ D a K ≤ 1 := by
  unfold D
  constructor <;> nlinarith [mul_nonneg s.a₀ s.pos.le,
    mul_le_mul_of_nonneg_left s.small s.a₀,s.a₁,s.small]

theorem dpos : 0 < D a K := by linarith [s.denom.1]

theorem tilt : 0 ≤ alpha a K A ∧ alpha a K A ≤ K := by
  unfold alpha
  constructor
  · exact add_nonneg (mul_nonneg s.dpos.le s.A₀) (mul_nonneg s.a₀ s.pos.le)
  · linarith [mul_le_mul_of_nonneg_right s.denom.2 s.A₀,
      mul_le_mul_of_nonneg_left s.small s.a₀,s.A₁,s.a₁,s.pos]

theorem cBound : |slope a K A| ≤ 2*K := by
  unfold slope
  have h := s.pos
  have h₀ := s.a₀
  have h₁ := s.tilt.1
  rw [abs_of_nonneg (div_nonneg (by positivity) s.dpos.le), div_le_iff₀ s.dpos]
  linarith [mul_le_mul_of_nonneg_left s.denom.1 h.le,
    mul_le_mul_of_nonneg_left (show alpha a K A ≤ 1/100 by linarith [s.tilt.2,s.small]) h.le,
    s.a₁]

theorem offBound : |a / D a K| ≤ 10*K := by
  rw [abs_of_nonneg (div_nonneg s.a₀ s.dpos.le), div_le_iff₀ s.dpos]
  linarith [mul_le_mul_of_nonneg_left s.denom.1 s.pos.le,s.a₁,s.pos]

theorem gainBound : |gain a K A - 1| ≤ 10*K := by
  have hu : alpha a K A ≤ 1 := by linarith [s.tilt.2,s.small]
  have e : gain a K A - 1 = (A*alpha a K A+a*K)/D a K := by
    unfold gain
    have := s.dpos.ne'
    field_simp
    unfold D
    ring
  rw [e, abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg s.A₀ s.tilt.1)
        (mul_nonneg s.a₀ s.pos.le)) s.dpos.le), div_le_iff₀ s.dpos]
  linarith [mul_le_mul_of_nonneg_left hu s.A₀,
    mul_le_mul_of_nonneg_left s.small s.a₀, mul_le_mul_of_nonneg_left s.denom.1 s.pos.le,
    s.A₁,s.a₁,s.pos]

theorem axes :
    (1 ≤ sq (leftD K A) ∧ sq (leftD K A) ≤ 1+K) ∧
    (1 ≤ sq (rightD K A) ∧ sq (rightD K A) ≤ 1+K) := by
  have ha : A ≤ 1 := by linarith [s.A₁,s.small]
  have h₁ : 0 ≤ K*(1-A) := mul_nonneg s.pos.le (by linarith)
  have h₂ : K*(1-A) ≤ K := by nlinarith [mul_nonneg s.pos.le s.A₀]
  have g := mul_le_mul h₂ h₂ h₁ s.pos.le
  have b := mul_le_mul_of_nonneg_left ha s.A₀
  have t := mul_le_mul_of_nonneg_left s.small s.pos.le
  simp only [sq, dot, leftD, rightD]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg A, sq_nonneg (K*(1-A)), s.A₁, s.pos]

theorem transverse :
    |(cross (leftD K A) (leftN a K A)).y| ≤ 2*K ∧
    |(cross (rightD K A) (rightN a K A)).x| ≤ 2*K := by
  have ha : A ≤ 1 := by linarith [s.A₁,s.small]
  have e := mul_le_mul_of_nonneg_right ha s.a₀
  have b := mul_nonneg s.A₀ s.a₀
  have d := mul_le_mul_of_nonneg_left ha s.pos.le
  simp only [cross, leftD, rightD, leftN, rightN, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [s.a₁,s.pos,mul_nonneg s.pos.le s.A₀]

theorem factors (r : ℝ) :
    |fL a K A r - U (leftD K A) r| ≤ 20*K ∧ |fR a K A r - U (rightD K A) r| ≤ 20*K :=
  ⟨factor_error s.axes.1.1 (by rw [abs_neg]; exact s.offBound) s.gainBound r,
   factor_error s.axes.2.1 s.offBound s.gainBound r⟩

theorem flatLarge :
    1/2 ≤ fL a K A (firstFlat (leftD K A) (slope a K A)) ∧
    1/2 ≤ fR a K A (firstFlat (rightD K A) (-slope a K A)) := by
  have h : 4*K ≤ 1 := by linarith [s.small, s.pos]
  constructor
  · have e := motion_flat s.axes.1.1 s.axes.1.2 h s.cBound
    linarith [s.small, (abs_le.mp (s.factors (firstFlat (leftD K A) (slope a K A))).1).1]
  · have e := motion_flat s.axes.2.1 s.axes.2.2 h
      (show |-slope a K A| ≤ 2*K by rw [abs_neg]; exact s.cBound)
    linarith [s.small, (abs_le.mp (s.factors (firstFlat (rightD K A) (-slope a K A))).2).1]

end Plate

theorem B_bound {d : V} (hd : 1 ≤ sq d) (r : ℝ) : |B d r| ≤ 2 := by
  have h := (abs_le.mp (motion_bounds hd r).2).1
  unfold C at h
  have g : 0 ≤ B d r := div_nonneg (by positivity) (chart_pos _ _).le
  rw [abs_of_nonneg g]
  nlinarith [mul_le_mul_of_nonneg_right hd g]

theorem core_shift {n T M E K L δ a A q u b N W t : ℝ} (s : Scale n T M E K L δ)
    (p : Plate K a A) (hq : |q-M| ≤ 2*E) (hu : |u| ≤ 1) (hb : |b| ≤ 2)
    (hN : |N| ≤ K) (hW : |W| ≤ 2*K) (ht : |t| ≤ n) :
    |t + (q / D a K * u * N + q / D a K * b * W)| ≤ 2*n := by
  have hp : 0 < M := by linarith [s.big,s.deep]
  have hq' : |q / D a K| ≤ 4*M := by
    rw [abs_div,abs_of_pos p.dpos,div_le_iff₀ p.dpos,abs_le]
    constructor <;> linarith [(abs_le.mp hq).1,(abs_le.mp hq).2,
        mul_le_mul_of_nonneg_left p.denom.1 hp.le,s.small]
  have hx : |q / D a K * u * N| ≤ 4*M*1*K := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hq' hu (abs_nonneg _) (by positivity)) hN
      (abs_nonneg _) (by positivity)
  have hy : |q / D a K * b * W| ≤ 4*M*2*(2*K) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hq' hb (abs_nonneg _) (by positivity)) hW
      (abs_nonneg _) (by positivity)
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add ht (le_trans (abs_add_le _ _) (add_le_add hx hy)))
  linarith [s.move,mul_pos hp s.kpos]

end SaddleKin
