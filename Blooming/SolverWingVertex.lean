import SolverWingZigzag

namespace TriangleTree.Balance.Zigzag
open Finset
noncomputable section
variable {n : ℕ}

def touches (v : ℕ) (j : Cut n) : Prop :=
  v = start j ∨ v = tip j ∨ v = stop j

theorem nearby {v : ℕ} {j k : Cut n} (a : touches v j) (b : touches v k) :
    k.val ≤ j.val+2 := by
  have h := order k
  have vk : start k ≤ v ∧ v ≤ stop k := by unfold touches at b; omega
  unfold touches tip at a
  split at a <;> unfold start stop at a vk <;> omega

open scoped Classical in
theorem incidence (n v : ℕ) : (univ.filter (touches (n:=n) v)).card ≤ 3 := by
  let s := univ.filter (touches (n:=n) v)
  by_cases ne : s.Nonempty
  · obtain ⟨j,hj,minimal⟩ := exists_min_image s Fin.val ne
    have small : s.image Fin.val ⊆ Icc j.val (j.val+2) := by
      intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨minimal k hk,nearby (mem_filter.mp hj).2 (mem_filter.mp hk).2⟩
    have h := card_le_card small
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at h
    change s.card ≤ 3
    omega
  · change s.card ≤ 3
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    decide

theorem path (j k : Cut n) (next : k.val = j.val+1) :
    (start k = tip j ∧ stop k = stop j) ∨ (start k = start j ∧ stop k = tip j) := by
  unfold tip start stop
  split <;> omega

#print axioms incidence
#print axioms path
end
end TriangleTree.Balance.Zigzag
