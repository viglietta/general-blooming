import BitGridMargin
import ShellHinge

namespace FreeNet.BitGrid
noncomputable section

def depth (t : ℕ) := 7 + 4*exponent t
def precision (t k b : ℕ) := b + depth t * (k+4)
def shiftBits (t k b : ℕ) := 2*precision t k b + b + 1

theorem dyadic (t : ℕ) : margin t = 1 / (2:ℝ)^depth t := by
  rw [margin,depth,pow_add,mul_comm 4,pow_mul]
  norm_num

theorem abs_bound {x : ℝ} {b : ℕ} (h : Height b x) : |x| ≤ 2^b := by
  obtain ⟨p,q,hq,hp,_,e⟩ := h.positive
  have a : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  calc
    |x| ≤ (q:ℝ)*|x| := le_mul_of_one_le_left (abs_nonneg _) a
    _ = |(p:ℝ)| := by rw [←e,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ q by linarith)]
    _ ≤ 2^b := by exact_mod_cast hp

theorem length_window {z : ℝ} {b : ℕ} (h : Height b (z^2)) (hz : 0 < z) :
    z ≤ 2^b ∧ 1 ≤ 2^b*z := by
  have a := abs_bound h
  have c := abs_bound h.inv
  rw [abs_of_pos (sq_pos_of_pos hz)] at a
  rw [←inv_pow,abs_of_pos (sq_pos_of_pos (inv_pos.mpr hz))] at c
  have le : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  constructor
  · nlinarith
  · rw [←div_le_iff₀ hz,one_div]
    nlinarith

def Under (μ : ℝ) (k : ℕ) (x : ℝ) := x ∈ Set.Icc ((1-μ^4)*μ^k) (μ^k)
def Over (μ : ℝ) (k : ℕ) (x : ℝ) := x ∈ Set.Icc (μ^k) ((1+μ^4)*μ^k)

theorem bracket (t k : ℕ) {b : ℕ} {z : ℝ} (hz : 0 < z) (h : Height b (z^2)) :
    ∃ l u : ℝ, Height (shiftBits t k b) l ∧ Height (shiftBits t k b) u ∧
      Under (margin t) k (l*z) ∧ Over (margin t) k (u*z) := by
  let m := precision t k b
  let D := (2:ℝ)^m
  let S := (margin t)^k
  have dp : 0 < D := by unfold D; positivity
  have mu := margin_range t
  have sp : 0 < S := pow_pos mu.1 _
  have su : S ≤ 1 := pow_le_one₀ mu.1.le (by linarith [mu.2])
  have hd : Height m D := (Height.two.pow m).mono (by omega)
  have ⟨zu,zl⟩ := length_window h hz
  have dy : D * ((margin t)^4*S) = 2^b := by
    unfold D m precision S
    rw [←pow_add,add_comm 4 k,dyadic,one_div,inv_pow,pow_add,←pow_mul]
    rw [mul_inv_cancel_right₀ (by positivity)]
  let n := ⌊D*S/z⌋₊
  have nl : (n:ℝ)*z ≤ D*S := (le_div_iff₀ hz).mp (Nat.floor_le (by positivity))
  have nu : D*S ≤ ((n:ℝ)+1)*z := (div_le_iff₀ hz).mp (Nat.lt_floor_add_one _).le
  have nb : (n:ℝ) ≤ 2^(m+b) := by
    rw [pow_add]
    apply le_of_mul_le_mul_right _ hz
    change (n:ℝ)*z ≤ D * _ * z
    rw [mul_assoc]
    exact nl.trans (mul_le_mul_of_nonneg_left (su.trans zl) dp.le)
  have lim : n + 1 ≤ 2^(m+b+1) := by
    have j : n ≤ 2^(m+b) := by exact_mod_cast nb
    exact Nat.lt_of_le_of_lt j (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨(n:ℝ)/D,((n:ℝ)+1)/D,?_,?_,?_,?_⟩
  · exact ((Height.natural n ((Nat.le_succ _).trans lim)).div hd).mono (by
      unfold shiftBits; dsimp [m]; omega)
  · rw [←Nat.cast_add_one]
    exact ((Height.natural _ lim).div hd).mono (by unfold shiftBits; dsimp [m]; omega)
  · change (1-(margin t)^4)*S ≤ (n:ℝ)/D*z ∧ (n:ℝ)/D*z ≤ S
    rw [div_mul_eq_mul_div,le_div_iff₀ dp,div_le_iff₀ dp]
    constructor <;> linarith only [dy,zu,nl,nu]
  · change S ≤ ((n:ℝ)+1)/D*z ∧ ((n:ℝ)+1)/D*z ≤ (1+(margin t)^4)*S
    rw [div_mul_eq_mul_div,le_div_iff₀ dp,div_le_iff₀ dp]
    constructor <;> linarith only [dy,zu,nl,nu]

end
end FreeNet.BitGrid
