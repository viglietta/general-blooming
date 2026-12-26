import SolverTreeRooted

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rooted
variable {ι κ : Type} (T : Rooted ι) (S : Rooted κ) (p : ι)

def join : Rooted (ι ⊕ κ) where
  root := .inl T.root
  parent := Sum.elim (fun i => .inl (T.parent i))
    (fun j => if j = S.root then .inl p else .inr (S.parent j))
  rank := Sum.elim T.rank (fun j => T.rank p + 1 + S.rank j)
  small := T.small
  drops := by
    rintro (i|j) a
    · exact T.drops i (fun h => a (congrArg Sum.inl h))
    simp only [Sum.elim_inr]
    split
    · simp only [Sum.elim_inl]; omega
    next e => exact Nat.add_lt_add_left (S.drops j e) _

theorem join_left (i j : ι) : (T.join S p).step (.inl i) (.inl j) ↔ T.step i j := by
  simp [step,join]
theorem join_link (j : κ) (i : ι) :
    (T.join S p).step (.inr j) (.inl i) ↔ j = S.root ∧ p = i := by
  by_cases e : j = S.root <;> simp [step,join,e]
theorem join_right (i j : κ) : (T.join S p).step (.inr i) (.inr j) ↔ S.step i j := by
  by_cases e : i = S.root <;> simp [step,join,e]

def line (n : ℕ) : Rooted (Fin (n+1)) where
  root := 0
  parent i := ⟨i.val-1,by omega⟩
  rank := Fin.val
  small := rfl
  drops i h := Nat.sub_lt (Fin.pos_of_ne_zero h) Nat.one_pos

#print axioms join_link
#print axioms line
end Rooted
end
end TriangleTree.Growth
