import GridAnchoredCurve
import QuantEdge

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid.Anchored
open EffectivePlane ExplicitNormal TriangleTree.Deform FreeNet.BitGrid

def bits (m : ℕ) := 3*(m+1)+4
def base (j : ℕ) : ℤ := 2^j - 1
def mix (j : ℕ) (x y : I) := base j • x + y

theorem mix_mod (j : ℕ) (x y : I) : same (base j) (mix j x y) y := by
  have h (u v : ℤ) : Int.ModEq (base j) (base j*u + v) v := by
    simpa only [zero_add] using (dvd_mul_right (base j) u).modEq_zero_int.add_right v
  simpa only [same,mix,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    using And.intro (h x.1 y.1) (And.intro (h x.2.1 y.2.1) (h x.2.2 y.2.2))

theorem sub_size {u v : R} {m : ℕ} (hu : ‖u‖ ≤ (2:ℝ)^m) (hv : ‖v‖ ≤ (2:ℝ)^m) :
    ‖u-v‖ ≤ (2:ℝ)^(m+1) := by
  rw [pow_succ,mul_two]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem signed_lt {x a b c : I} {m : ℕ}
    (hx : ‖integerLift x‖ ≤ (2:ℝ)^m) (ha : ‖integerLift a‖ ≤ (2:ℝ)^m)
    (hb : ‖integerLift b‖ ≤ (2:ℝ)^m) (hc : ‖integerLift c‖ ≤ (2:ℝ)^m) :
    |signed x a b c| < base (bits m) := by
  have v := triple_bound (sub_size ha hx) (sub_size hb hx) (sub_size hc hx)
  rw [integer_triple] at v
  have d : |(signed x a b c:ℝ)| < (base (bits m):ℝ) := by
    refine v.trans_lt ?_
    simp only [base,bits,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
    rw [pow_add _ (3*(m+1)) 4,Nat.mul_comm 3,pow_mul]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2^(m+1) from one_le_pow₀ (by norm_num)) (n:=3)]
  exact_mod_cast d

theorem mix_ne {x a b c : I} {m : ℕ} (h : signed x a b c ≠ 0)
    (bound : |signed x a b c| < base m) (p q r s : I) :
    signed (mix m p x) (mix m q a) (mix m r b) (mix m s c) ≠ 0 := by
  have d := (vol_mod ((mix_mod m q a).sub (mix_mod m p x))
    ((mix_mod m r b).sub (mix_mod m p x)) ((mix_mod m s c).sub (mix_mod m p x))).symm
  intro e
  unfold signed at e
  rw [e,Int.modEq_zero_iff_dvd] at d
  have b' : |signed x a b c| < |base m| := bound.trans_le (le_abs_self _)
  exact h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using b' :
      (((signed x a b c).natAbs : ℕ):ℤ) < ((base m).natAbs:ℤ))))

theorem mix_lift (j : ℕ) (x y : I) :
    integerLift (mix j x y) = (2:ℝ)^j • integerLift x + (integerLift y-integerLift x) := by
  ext <;> simp [integerLift,mix,base] <;> ring

theorem mix_eq (b j : ℕ) (x y : I) :
    lift (grid (b+j) (mix j x y)) =
      lift (grid b x) + step (b+j) • (integerLift y-integerLift x) := by
  rw [lift_grid,lift_grid,mix_lift,smul_add,smul_smul,Quant.step_split b j]
  congr 2
  unfold step
  field_simp

theorem mix_fixed (b j : ℕ) (x : I) : grid (b+j) (mix j x x) = grid b x := by
  have h := mix_eq b j x x
  rw [sub_self,smul_zero,add_zero] at h
  simpa only [lift,Prod.ext_iff,Rat.cast_inj] using h

theorem mix_close {m : ℕ} (b : ℕ) {x y : I}
    (hx : ‖integerLift x‖ ≤ (2:ℝ)^m) (hy : ‖integerLift y‖ ≤ (2:ℝ)^m) :
    dist (lift (grid (b+bits m) (mix (bits m) x y))) (lift (grid b x)) ≤ step b := by
  have d := (sub_size hy hx).trans (pow_le_pow_right₀ (by norm_num)
    (show m+1 ≤ bits m by unfold bits; omega))
  rw [dist_eq_norm,mix_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (step_pos _),Quant.step_split]
  apply (mul_le_mul_of_nonneg_left d (mul_pos (step_pos b) (step_pos (bits m))).le).trans
  rw [mul_assoc,step,step]
  field_simp
  exact le_rfl

theorem coarse_coordinate (b : ℕ) (x : ℝ) :
    |(fraction b ⌊(2:ℝ)^b*x⌋:ℝ)-x| < step b := by
  rw [fraction_spec,abs_lt]
  have d : (0:ℝ) < 2^b := by positivity
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ d,add_mul,neg_mul,step,one_div,inv_mul_cancel₀ d.ne']
    linarith only [Int.lt_floor_add_one ((2:ℝ)^b*x)]
  · have t : (⌊(2:ℝ)^b*x⌋:ℝ)/(2:ℝ)^b ≤ x := (div_le_iff₀ d).mpr
      (by rw [mul_comm x]; exact Int.floor_le ((2:ℝ)^b*x))
    exact (sub_nonpos.mpr t).trans_lt (step_pos b)

theorem coarse_close (b : ℕ) (x : R) : dist (lift (grid b (coarse b x))) x < step b := by
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨coarse_coordinate _ _,coarse_coordinate _ _,coarse_coordinate _ _⟩

theorem coarse_size {B : ℕ} (b : ℕ) {x : R} (h : ‖x‖ ≤ 2^B) :
    ‖integerLift (coarse b x)‖ ≤ (2:ℝ)^(B+1+b) := by
  have d := norm_bound (coarse_close b x) h
  rw [lift_grid,norm_smul,Real.norm_eq_abs,abs_of_pos (step_pos _),step,one_div,
    inv_mul_le_iff₀ (by positivity)] at d
  rw [pow_add,mul_comm]
  exact d

theorem coarse_grid {p b : ℕ} (h : p ≤ b) (x : I) :
    grid b (coarse b (lift (grid p x))) = grid p x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  have each (i : ℤ) : fraction (p+v) ⌊(2:ℝ)^(p+v)*(fraction p i:ℝ)⌋ = fraction p i := by
    have t : (2:ℝ)^(p+v)*(fraction p i:ℝ) = ((2^v*i:ℤ):ℝ) := by
      simp only [fraction_spec,pow_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      field_simp
    rw [t,Int.floor_intCast]
    unfold fraction
    push_cast
    rw [pow_add]
    field_simp
  exact Prod.ext (each x.1) (Prod.ext (each x.2.1) (each x.2.2))

#print axioms mix_ne
#print axioms coarse_grid
end SaddleMount.TrianglePair.Approx.Grid.Anchored
end
