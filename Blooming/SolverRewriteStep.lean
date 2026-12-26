import SolverRewriteTerm
import SolverRewriteStop

namespace Bridge.Workspace.Rewrite
open Finset Radix

theorem pivot_nonzero {k D B u : ℕ} (r : 0 < rank k D B u) : pivot k D B u ≠ 0 := by
  intro he
  simp [rank,he] at r

theorem nextExp_le (D B i : ℕ) (p e : ℕ → ℕ) (j : ℕ) :
    nextExp D B i p e j ≤ B := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem target_spec (k D B L m : ℕ) (e : Powers)
    (deg : ∀ i < k, ∀ t < L, weight k (e i t) ≤ D)
    (size : (B+1)*(B+1)^k ≤ 2^m) (u : ℕ) (h : allowed k B u)
    (r : 0 < rank k D B u) (t : ℕ) (ht : t < L) :
    target k D B e u t < 2^m ∧ allowed k B (target k D B e u t) ∧
      rank k D B (target k D B e u t) < rank k D B u := by
  let i := pivot k D B u - 1
  let q := nextExp D B i (digits B u) (e i t)
  have ne := pivot_nonzero r
  have hp : i < k ∧ D < digits B u i :=
    last_pos D (digits B u) k (Nat.pos_of_ne_zero ne)
  have low : head k B u + 1 + weight k q ≤ B :=
    (next_weight k D B _ i _ _ hp.1 hp.2 h (deg i hp.1 t ht)).1
  have hq : ∀ j < k, q j ≤ B := fun j _ => nextExp_le _ _ _ _ _ j
  let a := head k B u + 1
  have head_eq : head k B (target k D B e u t) = head k B u + 1 := addr_head k B a q hq
  have wt : weight k (digits B (target k D B e u t)) = weight k q :=
    sum_congr rfl fun j hj => addr_digits k B a q hq j (mem_range.mp hj)
  refine ⟨?_,?_,?_⟩
  · exact lt_of_lt_of_le (add_pack_lt _ _ q (Nat.succ_pos _)
      (fun j hj => Nat.lt_succ_of_le (hq j hj)) (a:=head k B u+1) (by omega)) size
  · rw [allowed,head_eq,wt]
    exact low
  · rw [rank,rank,ite_eq_right ne,head_eq]
    split <;> omega

theorem advance (k D B L m : ℕ) (e : Powers) (c : Coefs) (z : ℝ × (ℕ → ℝ))
    (hz : System k D L e c z) (deg : ∀ i < k, ∀ t < L, weight k (e i t) ≤ D)
    (size : (B+1)*(B+1)^k ≤ 2^m) (u : ℕ) (h : allowed k B u)
    (r : 0 < rank k D B u) :
    (value k B z u = ∑ v ∈ range (2^m), (transfer k D B L e c u v : ℝ) * value k B z v) ∧
    ∀ v < 2^m, transfer k D B L e c u v ≠ 0 →
      allowed k B v ∧ rank k D B v < rank k D B u := by
  let i := pivot k D B u - 1
  have ne := pivot_nonzero r
  have hp : i < k ∧ D < digits B u i :=
    last_pos D (digits B u) k (Nat.pos_of_ne_zero ne)
  have spec := target_spec k D B L m e deg size u h r
  constructor
  · have eq : value k B z u =
        ∑ t ∈ range L, (c i t : ℝ) * value k B z (target k D B e u t) := by
      refine (term_reduce k D B L (head k B u) i (digits B u) e c z hz hp.1 hp.2 h
        (deg i hp.1)).trans ?_
      apply sum_congr rfl
      intro t _
      have bound : ∀ j < k, nextExp D B i (digits B u) (e i t) j ≤ B :=
        fun j _ => nextExp_le _ _ _ _ _ j
      exact congrArg ((c i t : ℝ) * ·) (value_addr k B _ _ bound z).symm
    rw [eq]
    simp only [transfer,ite_eq_right ne,Int.cast_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have bound := (spec t (mem_range.mp ht)).1
    simp [i,ite_mul,bound]
  · intro v _ hv
    by_cases e' : ∃ t < L, target k D B e u t = v
    · obtain ⟨t,ht,rfl⟩ := e'
      exact (spec t ht).2
    exfalso
    apply hv
    rw [transfer,ite_eq_right ne]
    exact sum_eq_zero fun t ht => ite_eq_right (fun a => e' ⟨t,mem_range.mp ht,a⟩)

#print axioms target_spec
#print axioms advance
end Bridge.Workspace.Rewrite
