import SolverBoxBoundarySplit
import SolverParamSplit

namespace Bridge.Workspace.Triangular.BoxCut
open Finset Rewrite LeanCanny.ETR Extremum
noncomputable section

def join {a k : ℕ} (d : ℕ) (z : Fin k → ℝ) (p : Fin a → ℝ) (j : Fin d) :=
  if h : j.val < a then p ⟨j.val,h⟩ else Formula.extend z (j.val-a)

def sectionAt {k : ℕ} (a M : ℕ) (c : Polar.Table) (A B : ℕ) (z : Fin k → ℝ) (u : ℕ) : ℝ :=
  ∑ v ∈ range ((M+1)^k), (c (A*(M+1)^(a+k)+(v*(M+1)^a+u)) B : ℝ) *
    Polar.mon k (Formula.extend z) (digits M v)

variable {a k d M : ℕ}

theorem join_cont (a d : ℕ) (z : Fin k → ℝ) : Continuous (join (a:=a) d z) := by
  apply continuous_pi
  intro j
  by_cases h : j.val < a
  · simp only [join,dite_eq_left h]
    exact continuous_apply _
  · simp only [join,dite_eq_right h]
    exact continuous_const

theorem split_product (z : Fin k → ℝ) (p : Fin a → ℝ) {u : ℕ} (hu : u < (M+1)^a) (v : ℕ) :
    Polar.mon (a+k) (Formula.extend (join (a+k) z p)) (digits M (v*(M+1)^a+u)) =
      Polar.mon k (Formula.extend z) (digits M v) * Polar.mon a (Formula.extend p) (digits M u) := by
  have low (j : ℕ) (hj : j < a) : digits M (v*(M+1)^a+u) j = digits M u j := by
    have eq := Radix.get_add_pack (M+1) a (digits M u) (Nat.succ_pos _)
      (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _)) v j hj
    have packed : Radix.pack (M+1) a (digits M u) = u := Radix.pack_get _ _ _ (Nat.succ_pos _) hu
    rw [packed] at eq
    exact eq
  have high (j : ℕ) : digits M (v*(M+1)^a+u) (a+j) = digits M v j := by
    unfold digits Radix.get
    rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_comm (v*_),Nat.add_mul_div_right _ _
      (pow_pos (Nat.succ_pos M) _),Nat.div_eq_of_lt hu,zero_add]
  simp only [Polar.mon]
  rw [prod_range_add,mul_comm]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun j hj => by
      have h := mem_range.mp hj
      simp [Formula.extend,join,show a+j < a+k by omega,high,h])
    (prod_congr rfl fun j hj => by
      have h := mem_range.mp hj
      simp [Formula.extend,join,show j < a+k by omega,low j h,h])

theorem split_coeff (eq : d = a+k) (M A B : ℕ) (c : Polar.Table)
    (z : Fin k → ℝ) (p : Fin a → ℝ) :
    Param.coeff M c (join d z p) A B =
      expand a M (sectionAt a M c A B z) (Formula.extend p) := by
  subst d
  rw [Param.coeff,show (M+1)^(a+k) = (M+1)^k*(M+1)^a by rw [pow_add,mul_comm],
    Grid.sum_blocks,sum_comm,expand]
  refine sum_congr rfl fun u hu => ?_
  rw [sectionAt,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_assoc,mul_comm ((M+1)^k) ((M+1)^a),← pow_add]
  exact congrArg (_ * ·) (split_product z p (mem_range.mp hu) v)

#print axioms split_coeff
end
end Bridge.Workspace.Triangular.BoxCut
