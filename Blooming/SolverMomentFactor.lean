import SolverPolyInputs
import SolverPolyProduct
import SolverGramTestThom
import SolverSignedReal

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset Features
noncomputable section

def factor (d : ℕ) (p q : Poly) (j : ℕ) : Poly :=
  if j = d+1 then q else if j = 0 then 1 else if j ≤ d then derivative^[j] p else 1

variable {X : Type} {s : X → Word} {P Q : X → Poly} {d j : X → ℕ}

theorem factor_space (hd : Short s d) (hp : PolyAccess s P) (hq : PolyAccess s Q)
    (hj : Short s j) : PolyAccess s (fun x => factor (d x) (P x) (Q x) (j x)) := by
  have a := PolyAccess.cond (hj.le_bit hd) (hp.derive hj) (PolyAccess.one s)
  have b := PolyAccess.cond hj.zero_bit (PolyAccess.one s) a
  simpa only [decide_eq_true_eq,factor] using PolyAccess.cond (hj.eq_bit hd.succ) hq b

theorem factor_degree (d : ℕ) (p q : Poly) (j : ℕ) (dp : natDegree p ≤ d) :
    natDegree (factor d p q j) ≤ d + natDegree q := by
  have one := (mono_exact 0 (one_ne_zero : (1 : ℝ) ≠ 0)).eq
  rw [Polynomial.monomial_zero_one] at one
  have b : natDegree (derivative^[j] p) ≤ d := by
    induction j with
    | zero => exact dp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (derivative_bound ih).trans (Nat.sub_le _ _)
  unfold factor
  split_ifs <;> omega

theorem factor_sign {d : ℕ} {p : Poly} (dp : natDegree p ≤ d) (q : Poly) (j : ℕ) (x : ℝ) :
    signed ((factor d p q j).eval x) =
      atom (signatureInt d p.coeff x) (signed (q.eval x)) j := by
  have one : signed 1 = 1 := signed_pos one_pos
  cases j with
  | zero => simp [factor,atom,token,one]
  | succ j =>
    by_cases h : j = d
    · simp [factor,atom,h]
    · by_cases a : j < d <;>
        simp [atom,factor,h,token,a,signatureInt,one]
      exact congrArg signed (eval_jet dp (j+1) x)

theorem signed_prod (n : ℕ) (g : ℕ → ℝ) :
    signed (∏ i ∈ range n, g i) = ∏ i ∈ range n, signed (g i) := by
  induction n with
  | zero => simpa using signed_pos (show (0 : ℝ) < 1 from one_pos)
  | succ n ih => rw [prod_range_succ,prod_range_succ,signed_mul,ih]

#print axioms factor_space
#print axioms factor_sign
end
end FiniteDrawing.FiniteZero.Thom
