import SolverTriangularAxisLaw
import SolverParamGrid
import SolverGridSpace

namespace Bridge.Workspace.Envelope
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Finset Rewrite
open Emit (ones)
noncomputable section

def count (k M N : ℕ) := (M+1)^k * (N+1)
def exps (M N l : ℕ) := digits M (l/(N+1))
def data (k M N A : ℕ) (c : Polar.Table) (a : ℤ) (l j : ℕ) :=
  c (A * (M+1)^(1+k) + (l/(N+1) * (M+1) + j)) (l%(N+1)) *
    a^(k*M - weight k (exps M N l))

theorem weight_bound (k M u : ℕ) : weight k (digits M u) ≤ k*M := by
  calc
    _ ≤ ∑ _j ∈ range k, M := sum_le_sum fun _ _ =>
      Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    _ = _ := by simp

theorem expand {k : ℕ} (M N A : ℕ) (c : Polar.Table) (a : ℤ) (z : Fin k → ℝ)
    (v t : ℝ) (Y : ℕ → ℝ) (low : ∀ i < k, Y i = (a : ℝ) * Formula.extend z i) :
    (∑ l ∈ range (count k M N), ∑ j ∈ range (M+1),
      (data k M N A c a l j : ℝ) * (v ^ j * t ^ (l%(N+1))) * Polar.mon k Y (exps M N l)) =
    (a : ℝ)^(k*M) * Extremum.twoValue N M (Triangular.LocalAxis.rows M c A z) v t := by
  have scale (u : ℕ) : Polar.mon k Y (digits M u) =
      (a : ℝ)^(weight k (digits M u)) * Polar.mon k (Formula.extend z) (digits M u) := by
    rw [← Param.Interp.mon_scale]
    unfold Polar.mon
    exact prod_congr rfl fun j hj => by rw [low j (mem_range.mp hj)]
  rw [count,Grid.sum_blocks,sum_comm]
  simp only [Extremum.twoValue,Thom.value,Triangular.LocalAxis.rows,Triangular.BoxCut.sectionAt,
    pow_one,sum_mul,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
  have lt := mem_range.mp hb
  simp only [data,exps,Nat.add_comm (u*(N+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt,scale,
    Int.cast_mul,Int.cast_pow]
  have e : (a : ℝ)^(k*M) =
      (a : ℝ)^(k*M-weight k (digits M u)) * (a : ℝ)^(weight k (digits M u)) := by
    rw [← pow_add,Nat.sub_add_cancel (weight_bound _ _ _)]
  rw [e]
  ring

variable {X : Type} {s : X → Word} {k M N A : X → ℕ} {c : X → Polar.Table} {a : X → ℤ}

theorem powers_space (hM : Short s M) (hN : Short s N) :
    FastPowers s (fun x _ => exps (M x) (N x)) := by
  intro Y u x i l j ctx _ hl hj
  exact digits_space (hM.lift x ctx) (hl.div (hN.succ.lift x ctx)) hj

theorem data_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hA : Short s A) (hc : Walk.Entries s c) (ha : ExactInt s a) :
    Walk.Entries s (fun x => data (k x) (M x) (N x) (A x) (c x) (a x)) := by
  have top := hA.mul (hM.succ.radixPow ((Space.unaryConst s 1).unaryAdd hk))
  intro Y u x l j ctx hl hj
  have m := hM.lift x ctx
  have n := hN.succ.lift x ctx
  have dim := (Short.ofUnary hk).lift x ctx
  have digit := hl.div n
  have elem := hc x ctx ((top.lift x ctx).add ((digit.mul m.succ).add hj)) (hl.rem n)
  exact elem.mul ((ha.lift x ctx).pow ((dim.mul m).sub (Grid.weight_space dim m digit)))

#print axioms expand
#print axioms data_space
end
end Bridge.Workspace.Envelope
