import StripAdditiveRecover

namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane TrianglePair.Approx.Quant PairedInteger

variable {m i k : ℕ} {p : Fin m → Plane} {u : Fin m → ℚ}

theorem sum_control (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (hr : ∀ j, 1 ≤ (u j)^2) {H : ℚ} (height : ∀ j, |(p j).2| ≤ H) (hi : i ≤ m) :
    let t := (driftSum p u i)
    dot t.1 t.1 ≤ (i:ℚ)^2 ∧ |t.2| ≤ i*H := by
  induction i with
  | zero => simp [driftSum,dot]
  | succ i ih =>
    let j : Fin m := ⟨i,hi⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have hu : (u j)⁻¹ ^ 2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ (hr j)
    have e := add_error (show 0 ≤ (i:ℚ) by positivity) (ε:=1)
      (show dot (driftSum p u i).1 (driftSum p u i).1 ≤ (i:ℚ)^2*1 by simpa using a)
      (show dot ((u j)⁻¹ • (p j).1) ((u j)⁻¹ • (p j).1) ≤ 1 by
        rw [dot_scale,dot_comm,dot_scale,unit,mul_one,←sq];exact hu)
    rw [driftSum]
    simp only [dite_eq_left (show i < m from hi),Nat.cast_succ,Prod.fst_add,Prod.smul_fst,
      Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    refine ⟨by simpa only [mul_one] using e,?_⟩
    have w : |(u j)⁻¹| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hu
    have q := (mul_le_of_le_one_left (abs_nonneg (p j).2) w).trans (height j)
    rw [←abs_mul] at q
    exact (abs_add_le _ _).trans ((add_le_add b q).trans_eq (by ring))

theorem root_bound (q : ℚ) (k : ℕ) : |Bisect.root q k| ≤ 1 := by
  obtain ⟨_,t,h,e⟩ := Bisect.lattice q k
  rw [Bisect.root,e,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h.le

theorem record_bound (n : Plane) (k b : ℕ) :
    |recordOffset n k b| ≤ (2:ℚ)^k := by
  rw [recordOffset,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^k)]
  apply mul_le_of_le_one_right (by positivity)
  rw [component]
  split
  · rw [abs_neg]; apply root_bound
  apply root_bound

theorem pin_bound (s : ℚ) (q : Bool) (k i : ℕ) :
    |(Station.pin s q k i).2| ≤ (2:ℚ)^(k+4) := record_bound _ _ _

def SmallCorrection (k : ℕ) (d : Plane) :=
  dot d.1 d.1 ≤ ((1:ℚ)/2^(normalBits k))^2 ∧ |d.2| ≤ (1:ℚ)/2^(normalBits k)

theorem correction_small (unit : ∀ j, dot (p j).1 (p j).1 = 1)
    (hr : ∀ j, 1 ≤ (u j)^2) (height : ∀ j, |(p j).2| ≤ (2:ℚ)^(k+4)) (hi : i ≤ m)
    (h : 3 ≤ k) (bound : (i:ℚ) ≤ 2^k) :
    SmallCorrection k ((2/parameter k) • driftSum p u i) := by
  have z : 0 < (2:ℚ)/parameter k := by unfold parameter;positivity
  have e : (2/parameter k) * ((i:ℚ) * 2^(k+4)) ≤ 1/2^(normalBits k) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (by positivity))
      z.le).trans
    rw [parameter,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,←pow_add,←pow_succ',←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold normalBits; omega)
  have t : (2/parameter k) * (i:ℚ) ≤ 1/2^(normalBits k) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))) z.le).trans e
  obtain ⟨a,b⟩ := sum_control unit hr height hi
  constructor
  · rw [Prod.smul_fst,dot_scale,dot_comm,dot_scale,←mul_assoc,←sq]
    exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
      (by rw [←mul_pow];exact pow_le_pow_left₀ (mul_nonneg z.le (by positivity)) t _)
  · rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos z]
    exact (mul_le_mul_of_nonneg_left b z.le).trans e

#print axioms correction_small
end SaddleMount.Strip.Source
