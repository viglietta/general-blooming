import SolverRewriteRep
import SolverTensor

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Radix Finset
noncomputable section

def mon (k : ℕ) (z : ℕ → ℝ) (p : ℕ → ℕ) := ∏ j ∈ range k, z j ^ p j

theorem seed_ok (k B : ℕ) (p : ℕ → ℕ) (h : weight k p ≤ B) (z : ℕ → ℝ) :
    addr k B 0 p < (B+1)*(B+1)^k ∧ allowed k B (addr k B 0 p) ∧
      value k B (1,z) (addr k B 0 p) = mon k z p := by
  have le (j : ℕ) (hj : j < k) : p j ≤ B :=
    (single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans h
  refine ⟨add_pack_lt _ _ p (Nat.succ_pos _) (fun j hj => Nat.lt_succ_of_le (le j hj))
      (Nat.succ_pos B),?_,?_⟩
  · have eq : (∑ j ∈ range k, digits B (addr k B 0 p) j) = ∑ j ∈ range k, p j := sum_congr rfl
      (fun j hj => addr_digits k B 0 p le j (mem_range.mp hj))
    rw [allowed,addr_head _ _ _ _ le,zero_add,weight,eq]
    exact h
  · rw [value_addr k B 0 p le]
    simp [mon]

theorem terminal_one (k D B : ℕ) (le : D ≤ B) (z : ℕ → ℝ) (a u : ℕ) (hu : u < (D+1)^k) :
    value k B (1,z) (terminal k D B (a*(D+1)^k+u)) = mon k z (digits D u) := by
  have small (i : ℕ) (_ : i < k) : digits D (a*(D+1)^k+u) i ≤ B :=
    (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos D))).trans le
  rw [terminal,value_addr _ _ _ _ small]
  simp only [inv_one,one_pow,one_mul,mon]
  refine prod_congr rfl fun j hj => ?_
  have eq := get_add_pack (D+1) k (digits D u) (Nat.succ_pos _)
    (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _)) a j (mem_range.mp hj)
  have packed : pack (D+1) k (digits D u) = u := pack_get (D+1) k u (Nat.succ_pos D) hu
  rw [packed] at eq
  exact congrArg (z j ^ ·) eq

def collapsed (k D B L m : ℕ) (e : Powers) (c : Coefs) (p : ℕ → ℕ) (u : ℕ) : ℤ :=
  ∑ a ∈ range (B+1), Walk.pow m (transfer k D B L e c) (B+1)
    (addr k B 0 p % 2^m) (terminal k D B (a*(D+1)^k+u) % 2^m)

theorem reduce (k D B L m : ℕ) (e : Powers) (c : Coefs) (p : ℕ → ℕ)
    (le : D ≤ B) (hp : weight k p ≤ B)
    (deg : ∀ i < k, ∀ t < L, weight k (e i t) ≤ D)
    (size : (B+1)*(B+1)^k ≤ 2^m) (z : ℕ → ℝ) (hz : System k D L e c (1,z)) :
    mon k z p = ∑ u ∈ range ((D+1)^k), (collapsed k D B L m e c p u : ℝ) *
      mon k z (digits D u) := by
  let rows := (B+1)*(D+1)^k
  let out := terminal k D B
  let T := transfer k D B L e c
  let g := value k B (1,z)
  have ho (a : ℕ) (ha : a < rows) : out a < 2^m :=
    (terminal_lt k D B a le ha).trans_le size
  obtain ⟨small,valid,eq⟩ := seed_ok k B p hp z
  have limit := small.trans_le size
  rw [← eq]
  refine Eq.trans (Walk.propagate m T g (rank k D B) (allowed k B) rows out (fun a => g (out a))
    ho (fun u _ ha hr => stop k D B L m e c (1,z) le u ha hr)
      (fun u _ ha hr => advance k D B L m e c (1,z) hz deg size u ha hr)
        (B+1) _ limit valid (rank_bound _ _ _ _)) ?_
  unfold rows
  rw [Grid.sum_blocks,sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [collapsed,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have b : a*(D+1)^k+u < rows := by
    apply lt_of_lt_of_le (Nat.add_lt_add_left (mem_range.mp hu) _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (mem_range.mp ha)
  have high : terminal k D B (a*(D+1)^k+u) < 2^m := ho _ b
  simp only [g,out,Nat.mod_eq_of_lt limit,Nat.mod_eq_of_lt high,
    terminal_one k D B le z a u (mem_range.mp hu),T]

#print axioms reduce
end
end Bridge.Workspace.Triangular.Fixed
