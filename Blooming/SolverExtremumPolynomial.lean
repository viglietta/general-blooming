import SolverPolarGrid
import SolverRationalMath
import SolverIndexLocal

namespace Bridge.Workspace.Extremum
open Filter Topology Set Metric
noncomputable section

open FiniteDrawing.FiniteZero.Thom Rational
open Finset Rewrite Grid Polar Radix

def expand (k M : ℕ) (a : ℕ → ℝ) (T : ℕ → ℝ) : ℝ :=
  ∑ u ∈ Finset.range ((M+1)^k), a u * ∏ j ∈ Finset.range k, T j ^ digits M u j

theorem zero_coeff (k M : ℕ) (a : ℕ → ℝ) (zero : ∀ T, expand k M a T = 0)
    (u : ℕ) (hu : u < (M+1)^k) : a u = 0 := by
  obtain ⟨w,hw⟩ := moment_exists M
  have z : (∑ v ∈ Finset.range ((M+1)^k), expand k M a (grid M v) * (kernel k M w u v : ℝ)) = 0 :=
    sum_eq_zero fun v _ => by rw [zero,zero_mul]
  simp only [expand,sum_mul,mul_assoc] at z
  rw [sum_comm] at z
  have each (j : ℕ) (hj : j ∈ Finset.range ((M+1)^k)) :
      (∑ v ∈ Finset.range ((M+1)^k), a j * ((∏ l ∈ Finset.range k, grid M v l ^ digits M j l) *
        (kernel k M w u v : ℝ))) = a j * (if u = j then (scale M w : ℝ)^k else 0) := by
    rw [← mul_sum,box_extract k M w hw (digits M j) (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _)) u hu]
    rw [show pack (M+1) k (digits M j) = j from pack_get _ _ _ (Nat.succ_pos _) (mem_range.mp hj)]
  rw [sum_congr rfl each,sum_eq_single_of_mem _ (Finset.mem_range.mpr hu)] at z
  · rw [ite_eq_left rfl] at z
    exact (mul_eq_zero.mp z).resolve_right (pow_ne_zero k (scale_real_pos hw).ne')
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]

theorem bounded_zero {d : ℕ} {f : ℝ → ℝ} (h : Bounded d f)
    (z : ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨p,_,hp⟩ := h
  by_cases zero : p = 0
  · rw [← hp,zero,Polynomial.eval_zero]
  obtain ⟨δ,hδ,incl⟩ := Metric.mem_nhds_iff.mp z
  have sub : Set.Ioo 0 δ ⊆ {x | p.eval x = 0} := by
    intro x hx
    rw [Set.mem_ofPred_eq,hp]
    exact incl (show x ∈ Metric.ball 0 δ from by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]
      exact hx.2)
  exact (Set.Ioo_infinite hδ ((finite_roots zero).1.subset sub)).elim

def line (A B : ℕ → ℝ) (t : ℝ) (j : ℕ) := A j + t * (B j - A j)

theorem bounded_monomial (k M u : ℕ) (A B : ℕ → ℝ) :
    Bounded (k*M) (fun t => ∏ j ∈ Finset.range k, line A B t j ^ digits M u j) := by
  induction k with
  | zero => simpa using Bounded.const 1
  | succ k ih =>
    have l : Bounded 1 (fun t => line A B t k) :=
      ((Bounded.const _).mono (Nat.zero_le _)).add (Bounded.linear _)
    have b : digits M u k ≤ M := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    simpa only [prod_range_succ,Nat.succ_mul] using
      ih.mul ((l.pow (digits M u k)).mono (by simpa using b : digits M u k * 1 ≤ M))

theorem line_zero (k M : ℕ) (a : ℕ → ℝ) (A : ℕ → ℝ)
    (h : ∀ᶠ T in 𝓝 A, expand k M a T = 0) (B : ℕ → ℝ) : expand k M a B = 0 := by
  have cont : Continuous (line A B) :=
    continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)
  have z : ∀ᶠ t in 𝓝 (0 : ℝ), expand k M a (line A B t) = 0 := by
    have ht := cont.tendsto 0
    rw [show line A B 0 = A from funext fun j => by simp [line]] at ht
    exact ht.eventually h
  have b : Bounded (0+k*M) (fun t => expand k M a (line A B t)) := by
    apply Bounded.sum (v:=fun u t => a u *
      ∏ j ∈ Finset.range k, line A B t j ^ digits M u j) ((M+1)^k)
    exact fun u => (Bounded.const _).mul (bounded_monomial _ _ _ _ _)
  have one : line A B 1 = B := by funext j; simp [line]
  exact one ▸ bounded_zero b z 1

theorem open_zero (k M : ℕ) (a : ℕ → ℝ) (A : ℕ → ℝ)
    (h : ∀ᶠ T in 𝓝 A, expand k M a T = 0) : ∀ u < (M+1)^k, a u = 0 :=
  zero_coeff k M a (line_zero k M a A h)

#print axioms open_zero

end
end Bridge.Workspace.Extremum
