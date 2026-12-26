import SolverWingPermutation

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {n : ℕ} (room : 26 ≤ n)

def group (i : Fin n) := min (i.val / 26) (n / 26 - 1)
def offset (i : Fin n) := 26 * group i
def width (n g : ℕ) := if g + 1 = n / 26 then n - 26 * g else 26
def length (i : Fin n) := width n (group i)

include room in
theorem spec (i : Fin n) : 26 ≤ length i ∧ length i ≤ 51 ∧
    offset i + length i ≤ n ∧ offset i ≤ i.val ∧ i.val < offset i + length i := by
  unfold length width offset group
  split <;> omega

include room in
theorem stable (i j : Fin n) (a : offset i ≤ j.val) (b : j.val < offset i + length i) :
    group j = group i := by
  unfold length width offset group at *
  split at b <;> omega

def localIndex (i : Fin n) : Fin (length i) :=
  ⟨i.val - offset i,by have := spec room i; omega⟩

def place (i : Fin n) : Fin (length i) ↪ Fin n where
  toFun j := ⟨offset i + j.val,by have := spec room i; omega⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem rebuild (i : Fin n) : place room i (localIndex room i) = i := by
  apply Fin.ext
  exact Nat.add_sub_of_le (spec room i).2.2.2.1

theorem stays (i : Fin n) (j : Fin (length i)) : group (place room i j) = group i :=
  stable room _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)

theorem restrict_card {X Y : Type} [Fintype X] [Fintype Y]
    (f : X ↪ Y) (P : Y → Prop) :
    (univ.filter fun i => P (f i)).card ≤ (univ.filter P).card := by
  apply card_le_card_of_injOn f
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact f.injective.injOn

#print axioms stays
#print axioms restrict_card
end
end TriangleTree.Comparisons.Local
