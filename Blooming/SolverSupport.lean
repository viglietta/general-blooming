import SolverWalkDet
import SolverSeriesDegree

namespace Bridge.Workspace.Walk
open Finset

variable (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ)

theorem erase_left (hi : i ∈ S) :
    den A S * E A S i j = den A (S.erase i) * E A (S.erase i) i j := by
  have h := hit A (S.erase i) i i j (notMem_erase i S)
  have d := den_insert A (S.erase i) i (notMem_erase i S)
  rw [insert_erase hi] at h d
  rw [d,_root_.mul_assoc,h,factor]
  ring

theorem erase_right (hj : j ∈ S) :
    den A S * E A S i j = den A (S.erase j) * E A (S.erase j) i j := by
  have h := hit A (S.erase j) j i j (notMem_erase j S)
  have d := den_insert A (S.erase j) j (notMem_erase j S)
  rw [insert_erase hj] at h d
  rw [d,_root_.mul_assoc,h,factor]
  ring

theorem den_support : Small S.card (den A S) ∧
    ∀ a b, Small (S.card+1) (den A S * E A S a b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have vertex (k : ℕ) (hk : k ∈ S) (b : ℕ) : Small S.card (den A S * E A S k b) := by
      rw [erase_left A S k b hk]
      have size := card_erase_add_one hk
      exact ((ih _ (erase_ssubset hk)).2 k b).raise size.le
    have poly : Small S.card (den A S) := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
      · rw [den_empty]
        exact small_one _
      have d := den_insert A (S.erase k) k (notMem_erase k S)
      rw [insert_erase hk] at d
      rw [d,factor,mul_sub,mul_one]
      obtain ⟨a,b⟩ := ih _ (erase_ssubset hk)
      exact (a.raise (card_le_card (erase_subset _ _))).sub
        ((b k k).raise (card_erase_add_one hk).le)
    refine ⟨poly,fun a b => ?_⟩
    rw [expand A S a b,mul_add,Finset.mul_sum]
    apply (poly.mul_step _).add
    apply small_sum
    intro k hk
    rw [mul_left_comm]
    exact (vertex k hk b).step_mul _

theorem inside (hj : j ∈ S) :
    Small S.card (den A S * E A S i j) := by
  rw [erase_right A S i j hj]
  exact ((den_support A (S.erase j)).2 i j).raise (card_erase_add_one hj).le

#print axioms den_support
#print axioms inside
end Bridge.Workspace.Walk
