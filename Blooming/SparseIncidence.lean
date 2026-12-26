import Boxes

namespace FreeNet.Network
noncomputable section
variable {E V : Type} (G : Network E V)

abbrev rowsAt (j₀ : V) (l : L E) := {k : R V // (G.rect j₀ l k).isSome = true}
abbrev colsAt (j₀ : V) (k : R V) := {l : L E // (G.rect j₀ l k).isSome = true}

def testedAt (j₀ : V) : L E ⊕ R V → ℕ
  | .inl l => Nat.card (G.rowsAt j₀ l)
  | .inr k => Nat.card (G.colsAt j₀ k)

open Classical in
def badLabels (E V : Type) : Finset (L E ⊕ R V) :=
  {.inl .v,.inl .w,.inr .g,.inr .p,.inr .q}

theorem badLabels_card (E V : Type) : (badLabels E V).card = 5 := by
  classical
  simp [badLabels]

theorem badLabels_left (l : L E) : Sum.inl l ∈ badLabels E V ↔ l = .v ∨ l = .w := by
  classical
  simp [badLabels]

theorem badLabels_right (k : R V) : Sum.inr k ∈ badLabels E V ↔
    k = .g ∨ k = .p ∨ k = .q := by
  classical
  simp [badLabels]

end
end FreeNet.Network
