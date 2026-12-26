import StripSourceLine

noncomputable section
namespace SaddleMount.Strip.Source
open FreeNet.Distributed.DividerSpine EffectivePlane

def tolerance (k : ℕ) : ℝ := 1/2^k

theorem tol_positive (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

variable {C : Chain} {k m : ℕ}

theorem tol_small (h : C.T ≤ 2^k) : tolerance k ≤ C.w := by
  rw [tolerance,div_le_iff₀ (by positivity : (0:ℝ) < 2^k)]
  linarith only [C.T_mul,mul_le_mul_of_nonneg_right h C.width.le]

theorem parameter_eq (k : ℕ) : (parameter k:ℝ) = (2^k:ℝ)^10 * 8 := by
  rw [parameter]
  push_cast
  rw [pow_add,mul_comm 10,pow_mul]
  norm_num

theorem index_bound (A : Cuts C m) (j : Fin m) : j.val ≤ A.mark j := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (A.sorted Fin.castSucc_lt_succ))

theorem power_budget (h : C.T ≤ 2^k) {i : ℕ} (hi : i ≤ C.n) :
    8*(2*(i:ℚ)+1) ≤ parameter k ∧
      5*(i:ℝ)^2*(32*C.T)/(parameter k:ℝ) ≤ tolerance k / 8 := by
  have l : (i:ℝ) ≤ C.n := by exact_mod_cast hi
  have a : 100*((i:ℝ)+1) ≤ C.T := by linarith only [l,C.big,Nat.cast_nonneg (α:=ℝ) C.n]
  have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have t : (0:ℝ) < 2^k := by positivity
  constructor
  · have z : 8*(2*(i:ℝ)+1) ≤ (parameter k:ℝ) := by
      rw [parameter_eq]
      have p : (2:ℝ)^k ≤ ((2:ℝ)^k)^10 := by
        simpa using pow_le_pow_right₀ h1 (show 1 ≤ (10:ℕ) by decide)
      linarith only [a,h,p,Nat.cast_nonneg (α:=ℝ) i]
    exact_mod_cast z
  · have u : 100*(i:ℝ) ≤ 2^k := by linarith only [a,h]
    have y : 5*(i:ℝ)^2*(32*C.T) ≤ ((2:ℝ)^k)^3 := by
      have v := mul_le_mul (pow_le_pow_left₀ (by positivity) u 2) h C.T_pos.le
        (by positivity)
      linarith only [v,mul_nonneg (sq_nonneg (i:ℝ)) C.T_pos.le]
    rw [tolerance,parameter_eq,div_le_iff₀ (by positivity : 0 < (2^k:ℝ)^10*8)]
    have p : ((2:ℝ)^k)^3 ≤ ((2:ℝ)^k)^9 :=
      pow_le_pow_right₀ h1 (show 3 ≤ (9:ℕ) by decide)
    apply (y.trans p).trans
    exact le_of_eq (by field_simp)

theorem power_for_radius {s : ℝ} (w : C.w = s^40) (pos : 0 < s)
    {d : ℕ} (h : 1/(2:ℝ)^d ≤ s) : C.T ≤ 2^(40*d) := by
  rw [Chain.T,w,mul_comm 40,pow_mul,← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ pos).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity : (0:ℝ)<2^d)).mp h)) 40

theorem offset_bounds (s : ℝ) (right : Bool) (A : Cuts C m) (j : Fin m)
    (h : C.T ≤ 2^k) :
    let i := A.mark j
    let δ := tolerance k
    mid i < C.exit i-C.w*δ ∧ C.exit i+C.w*δ < C.last ∧
      signed C s right (atOffset s right A j (-δ)) < -7*δ/10 ∧
      7*δ/10 < signed C s right (atOffset s right A j δ) ∧
      5*(j.val:ℝ)^2*(32*C.T)/(parameter k:ℝ) ≤ δ/8 := by
  have u := C.bracket_room (A.within j) (tol_positive k) (tol_small h)
  have v := margin s right A j (tol_positive k)
  exact ⟨u.1,u.2,v.1,v.2,(power_budget h ((index_bound A j).trans (A.within j).le)).2⟩

#print axioms offset_bounds
#print axioms power_for_radius
end SaddleMount.Strip.Source
end
