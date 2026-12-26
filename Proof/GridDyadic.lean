import GridMoment

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid
open EffectivePlane ExplicitNormal FreeNet.BitGrid

def tier (b k : ℕ) := 6*k+1+b

def numerator (b k : ℕ) (x : ℝ) (j : ℤ) : ℤ := modulus k * ⌊(2:ℝ)^b*x⌋ + j

def fraction (p : ℕ) (n : ℤ) : ℚ := n / (2:ℚ)^p

def coarse (b : ℕ) (x : R) : I :=
  (⌊(2:ℝ)^b*x.1⌋,⌊(2:ℝ)^b*x.2.1⌋,⌊(2:ℝ)^b*x.2.2⌋)

def grid (p : ℕ) (x : I) : V :=
  (fraction p x.1, fraction p x.2.1, fraction p x.2.2)

def point (b k : ℕ) (x : R) (i : ℕ) : V := grid (tier b k) (tag k (coarse b x) i)

theorem modulus_pos (k : ℕ) : 0 < modulus k := by unfold modulus; positivity

theorem id_small {i k : ℕ} (hi : i ≤ 2^k) {j : ℕ} (hj : j ≤ 3) :
    0 ≤ (i:ℤ)^j ∧ (i:ℤ)^j < modulus k := by
  have a : (i:ℤ) ≤ 2^k := by exact_mod_cast hi
  have h := pow_le_pow_left₀ (Int.natCast_nonneg _) a j
  rw [← pow_mul] at h
  refine ⟨by positivity, lt_of_le_of_lt h ?_⟩
  have b := Nat.mul_le_mul_left k hj
  exact pow_lt_pow_right₀ (by decide) (by omega)

theorem fraction_spec (p : ℕ) (n : ℤ) :
    (fraction p n : ℝ) = (n:ℝ)/(2:ℝ)^p := by simp [fraction]

theorem coordinate_error {x : ℝ} {j : ℤ} {k : ℕ} (b : ℕ)
    (hj : 0 ≤ j ∧ j < modulus k) :
    |(fraction (tier b k) (numerator b k x j):ℝ) - x| < step b := by
  let m : ℝ := modulus k
  let a : ℤ := ⌊(2:ℝ)^b*x⌋
  have hm : 0 < m := by unfold m; exact_mod_cast modulus_pos k
  have low : (a:ℝ) ≤ (2:ℝ)^b*x := Int.floor_le _
  have top : (2:ℝ)^b*x < (a:ℝ)+1 := Int.lt_floor_add_one _
  have l : (0:ℝ) ≤ j := by exact_mod_cast hj.1
  have t : (j:ℝ) < m := by unfold m; exact_mod_cast hj.2
  have h : (2:ℝ)^(tier b k) = m*(2:ℝ)^b := by simp [tier,m,modulus,pow_add]
  have eq : (numerator b k x j:ℝ) = m*(a:ℝ)+(j:ℝ) := by
    unfold numerator a m
    push_cast
    rfl
  have D : 0 < (2:ℝ)^b := by positivity
  rw [fraction_spec,eq,h,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (mul_pos hm D)]
    unfold step
    field_simp
    linarith only [mul_lt_mul_of_pos_left top hm,l]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ (mul_pos hm D)]
    unfold step
    field_simp
    linarith only [mul_le_mul_of_nonneg_left low hm.le,t]

theorem coordinate_bound {x : ℝ} {j : ℤ} {B k : ℕ} (b : ℕ)
    (hx : |x| ≤ 2^B) (hj : 0 ≤ j ∧ j < modulus k) :
    Height (B+1+tier b k) (fraction (tier b k) (numerator b k x j):ℝ) := by
  let y := (fraction (tier b k) (numerator b k x j):ℝ)
  have ht : |y-x| < step b := coordinate_error b hj
  have hy : |y| ≤ 2^(B+1) := by
    have r := abs_add_le (y-x) x
    rw [sub_add_cancel] at r
    rw [pow_succ]
    linarith only [r,ht,step_small b,hx,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=B)]
  have d : (2:ℝ)^(tier b k) * y = (numerator b k x j:ℝ) := by
    unfold y
    rw [fraction_spec,mul_div_cancel₀ _ (by positivity)]
  refine ⟨numerator b k x j,2^(tier b k),by positivity,?_,?_,?_⟩
  · have l := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2^(tier b k))
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(tier b k)),← abs_mul,d,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(tier b k)),mul_comm,← pow_add] at l
    exact_mod_cast l
  · rw [abs_of_pos (by positivity : (0:ℤ) < 2^(tier b k))]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · push_cast
    exact d

theorem point_error {i k : ℕ} (b : ℕ) (x : R) (hi : i ≤ 2^k) :
    dist (lift (point b k x i)) x < step b := by
  have l := id_small hi (j:=1) (by decide)
  rw [pow_one] at l
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨coordinate_error (x:=x.1) b l,
    coordinate_error (x:=x.2.1) b (id_small hi (j:=2) (by decide)),
    coordinate_error (x:=x.2.2) b (id_small hi (j:=3) (by decide))⟩

theorem point_bound {i k B : ℕ} (b : ℕ) {x : R} (hi : i ≤ 2^k) (hx : ‖x‖ ≤ 2^B) :
    Bound (B+1+tier b k) (point b k x i) := by
  have l := id_small hi (j:=1) (by decide)
  rw [pow_one] at l
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hx
  exact ⟨coordinate_bound b hx.1 l,
    coordinate_bound b hx.2.1 (id_small hi (j:=2) (by decide)),
    coordinate_bound b hx.2.2 (id_small hi (j:=3) (by decide))⟩

#print axioms point_error
#print axioms point_bound

end SaddleMount.TrianglePair.Approx.Grid
end
