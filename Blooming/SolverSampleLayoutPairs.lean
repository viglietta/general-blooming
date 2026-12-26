import SolverSampleLayout

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

theorem caps (i : ℕ) (lo : upper d n ≤ i) (hi : i ≤ 2*n+2) (y : Tile d n) :
    Separate (.cap i lo hi) y := by
  have := limits d n
  cases y with
  | cap j l u =>
    rcases lt_trichotomy i j with h|h|h
    · exact Or.inr (Or.inr (by simp only [Outside,indices]; omega))
    · subst j; exact Or.inl rfl
    exact Or.inr (Or.inl (by simp only [Outside,indices]; omega))
  | wing j =>
    exact .inr (.inl ⟨.inl (Nat.zero_le _),.inr ((bound _ _ _).trans lo),
      .inr ((bound _ _ _).trans (Nat.le_succ_of_le lo))⟩)
  | bar j =>
    exact .inr (.inl ⟨.inl (Nat.zero_le _),.inr ((bound _ _ _).trans lo),
      .inr ((bound _ _ _).trans (Nat.le_succ_of_le lo))⟩)
  | lip e =>
    subst d
    simp only [upper] at lo
    exact .inr (.inl (by simp only [Outside,indices]; omega))

theorem lips (e : d = .left) (y : Tile d n) :
    Separate (.lip e) y := by
  subst d
  have r (i : ℕ) : rep .left n i ≤ 2*n-1 ∨ 2*n+1 ≤ rep .left n i := by
    unfold rep
    simp only [upper]; split <;> omega
  cases y with
  | cap i l u => exact (caps i l u _).symm
  | wing j => exact .inr (.inr ⟨r _,r _,r _⟩)
  | bar i =>
    have := i.isLt
    exact .inr (.inr ⟨.inl (by simp only [indices]; omega),
      .inl (by simp only [indices]; omega),r _⟩)
  | lip _ => exact .inl rfl

theorem wings (d : Side) {i j : Cut n} (p : i < j) :
    Outside (indices (.wing i : Tile d n)) (indices (.wing j : Tile d n)) := by
  obtain ⟨x,y,z⟩ := nested p
  exact ⟨.inl (mono d n x),z.imp (mono d n) (mono d n),.inr (mono d n y)⟩

theorem bars (d : Side) {i j : Fin n} (p : i < j) :
    Outside (indices (.bar i : Tile d n)) (indices (.bar j : Tile d n)) := by
  have h : i.val + 1 < n := Nat.lt_of_le_of_lt p j.isLt
  simp only [Outside,indices,rep,ite_eq_left h]
  omega

theorem wing_bar (d : Side) (i : Cut n) (j : Fin n) :
    Separate (.wing i : Tile d n) (.bar j) := by
  have r (k : ℕ) : rep d n k ≤ 2*j.val ∨ rep d n (j.val+1) ≤ rep d n k := by
    rcases le_or_gt k j.val with h|h
    · exact .inl ((mono d n h).trans_eq (ite_eq_left j.isLt))
    exact .inr (mono d n h)
  exact .inr (.inl ⟨r _,r _,r _⟩)

theorem separate (x y : Tile d n) : Separate x y := by
  match x, y with
  | .cap i l u, g => exact caps i l u g
  | f, .cap i l u => exact (caps i l u f).symm
  | .lip e, g => exact lips e g
  | f, .lip e => exact (lips e f).symm
  | .wing i, .bar j => exact wing_bar d i j
  | .bar i, .wing j => exact (wing_bar d j i).symm
  | .wing i, .wing j =>
    rcases lt_trichotomy i j with p|rfl|p
    · exact .inr (.inl (wings d p))
    · exact .inl rfl
    exact .inr (.inr (wings d p))
  | .bar i, .bar j =>
    rcases lt_trichotomy i j with p|rfl|p
    · exact .inr (.inl (bars d p))
    · exact .inl rfl
    exact .inr (.inr (bars d p))

#print axioms separate
end Layout
end TriangleTree.Book.Clear.Order
