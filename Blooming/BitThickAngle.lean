import BitThickHinge

namespace FreeNet.BitGrid
open SaddleKin
noncomputable section

variable {t b : ℕ} {r f s : SaddleKin.V}

theorem dot_le (r f : SaddleKin.V) : |dot r f| ≤ lengthV r * lengthV f := by
  have h : SaddleKin.sq (cross r f) =
      SaddleKin.sq r * SaddleKin.sq f - dot r f ^ 2 := by
    simp only [SaddleKin.sq,cross,dot]; ring
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (SaddleKin.sq_nn _),Real.sq_sqrt (SaddleKin.sq_nn _)]
  exact sub_nonneg.mp (h ▸ SaddleKin.sq_nn (cross r f))

structure Transverse (r f : SaddleKin.V) : Prop where
  root : 0 < SaddleKin.sq r
  leaf : 0 < SaddleKin.sq f
  angle : |dot r f| ≤ lengthV r * lengthV f / 5

theorem Transverse.gram_ne (h : Transverse r f) : gram r f ≠ 0 := by
  have pos := mul_pos (positiveV h.root) (positiveV h.leaf)
  have lt := pow_lt_pow_left₀ (show |dot r f| < lengthV r * lengthV f by
    linarith [h.angle]) (abs_nonneg _) (show 2 ≠ (0:ℕ) by decide)
  rw [sq_abs,mul_pow,sq_length,sq_length] at lt
  exact (sub_pos.mpr lt).ne'

variable (a : Offset t b r 20 true) (d : Offset t b f 20 true)

theorem projection (h : Transverse r f) (s : SaddleKin.V) :
    |dot s (commonShift a d)| ≤ 3*margin t^20 * lengthV s := by
  let A := coefficient r f a.rhs d.rhs
  let B := coefficient f r d.rhs a.rhs
  let R := lengthV r
  let F := lengthV f
  have hp : 0 < R := positiveV h.root
  have hq : 0 < F := positiveV h.leaf
  have sp : 0 ≤ lengthV s := Real.sqrt_nonneg _
  have eq := intersect_ok h.gram_ne a.rhs d.rhs
  simp only [intersect,dot_add,dot_scale,dot_comm f r] at eq
  have r1 : A * R^2 + B * dot r f = a.distance * R := by
    unfold Offset.distance
    change _ = a.factor*R*R
    rw [mul_assoc,←pow_two]
    unfold R
    rw [sq_length]
    exact eq.1
  have r2 : B * F^2 + A * dot r f = d.distance * F := by
    unfold Offset.distance
    change _ = d.factor*F*F
    rw [mul_assoc,←pow_two]
    unfold F
    rw [sq_length,add_comm]
    exact eq.2
  have aux (X Y U V D : ℝ) (hu : 0 < U) (hd : D ∈ Set.Icc (margin t^20) (101/100*margin t^20))
      (he : X*U^2 + Y*dot r f = D*U) (ha : |dot r f| ≤ U*V/5) :
      |X| * U ≤ 101/100*margin t^20 + |Y| * V/5 := by
    have dp := (pow_pos (margin_range t).1 20).trans_le hd.1
    have k := abs_add_le (D*U) (-(Y*dot r f))
    rw [←sub_eq_add_neg,abs_neg] at k
    rw [←eq_sub_of_add_eq he,abs_mul,abs_of_nonneg (sq_nonneg U),abs_mul,
      abs_of_pos dp,abs_of_pos hu,abs_mul] at k
    apply le_of_mul_le_mul_right _ hu
    linarith only [k,mul_le_mul_of_nonneg_left ha (abs_nonneg Y),
      mul_le_mul_of_nonneg_right hd.2 hu.le]
  have l := aux A B R F _ hp a.thickness r1 h.angle
  have k := aux B A F R _ hq d.thickness r2 (by rw [mul_comm F]; exact h.angle)
  have u : |A| * R + |B| * F ≤ 3*margin t^20 := by
    linarith only [l,k,(pow_pos (margin_range t).1 20)]
  change |dot s (add (sm A r) (sm B f))| ≤ _
  rw [dot_add,dot_scale,dot_scale]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (dot_le s r) (abs_nonneg A),
    mul_le_mul_of_nonneg_left (dot_le s f) (abs_nonneg B),mul_le_mul_of_nonneg_right u sp]

end
end FreeNet.BitGrid
