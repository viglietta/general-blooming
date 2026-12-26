import SolverRewriteSeed
import SolverRewriteStep
import SolverRewriteMatrix
import SolverPropagation

namespace Bridge.Workspace.Rewrite
open Complexity Finset Walk

theorem represents (k D B L m M N i : ℕ) (e : Powers) (c : Coefs)
    (hi : i < k) (le : D ≤ B) (hb : M+N ≤ B)
    (deg : ∀ j < k, ∀ t < L, weight k (e j t) ≤ D)
    (size : (B+1)*(B+1)^k ≤ 2^m) :
    Represents (matrix k D B L m N i e c) ((B+1)*(D+1)^k) M N
      {p | System k D L e c p} i := by
  intro z hz
  let rows := (B+1)*(D+1)^k
  let out := terminal k D B
  let T := transfer k D B L e c
  let g := value k B z
  have ho (a : ℕ) (ha : a < rows) : out a < 2^m :=
    (terminal_lt k D B a le ha).trans_le size
  refine ⟨fun a => g (out a),fun a b => ?_⟩
  obtain ⟨small,valid,eq⟩ := seed_spec k B M N i z hi hb a b
  have limit := small.trans_le size
  rw [← eq]
  refine Eq.trans (propagate m T g (rank k D B) (allowed k B) rows out (fun a => g (out a))
    ho (fun u _ ha hr => stop k D B L m e c z le u ha hr)
      (fun u _ ha hr => advance k D B L m e c z hz deg size u ha hr)
        (B+1) _ limit valid (rank_bound _ _ _ _)) ?_
  apply sum_congr rfl
  intro j hj
  unfold matrix
  rw [Nat.mod_eq_of_lt limit,Nat.mod_eq_of_lt (ho j (mem_range.mp hj))]

#print axioms represents
end Bridge.Workspace.Rewrite
