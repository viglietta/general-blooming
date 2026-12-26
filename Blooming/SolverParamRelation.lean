import SolverParamPower

namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section
variable {k n B D E N L M m i u : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

open Polar (cols H expand row mon)

theorem flatten (k M N : ℕ) (A : ℤ) (f : ℕ → ℤ) (T : ℕ → ℝ) (y : ℝ) :
    H k M N (expand N A f) 0 T y =
      ∑ j ∈ range (cols k M N), (f j : ℝ) * (mon k T (digits M (j/(N+1))) *
        ((A : ℝ)*y)^(j%(N+1))) := by
  change (∑ b ∈ range (N+1), row k M (expand N A f) T b * y ^ b) = _
  simp only [row,sum_mul,cols]
  rw [sum_comm,Grid.sum_blocks]
  refine sum_congr rfl fun u _ => sum_congr rfl fun b hb => ?_
  have lt := mem_range.mp hb
  rw [Nat.add_comm (u*(N+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  rw [expand,Nat.add_comm b,Int.cast_mul,Int.cast_pow]
  unfold mon
  ring

theorem relation {A : ℤ} {f : ℕ → ℤ} {y : ℝ} (hi : i < n) (le : D ≤ N)
    (fit : M + N * E ≤ B) (size : rows k n B N ≤ 2^m)
    (deg : Degree k n D E L p e) (sol : Solves k n D L p e c T x) (hy : x i = (A : ℝ)*y)
    (ann : ∀ a < rows k n B D, (∑ j ∈ range (cols k M N),
      matrix k n B D M N L m i p e c a j * f j) = 0) :
    H k M N (expand N A f) 0 T y = 0 := by
  rw [flatten,← hy]
  simp_rw [column hi le fit size deg sol, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  have z := congrArg (fun b : ℤ => (b : ℝ) * val k n B N T x (terminal n D N a))
    (ann a (mem_range.mp ha))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero,zero_mul,sum_mul] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro j _
  ring

#print axioms relation

end
end Bridge.Workspace.Param
