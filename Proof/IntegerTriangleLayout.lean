import SolverSampleLayout

namespace TriangleTree.Book.Clear.Order.Layout
open SaddleKin (Side)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag

theorem separated_reps (d : Side) {n i j : ℕ} (lt : i < j) (hi : j ≤ n) :
    rep d n i + 2 ≤ rep d n j := by
  have := limits d n
  unfold rep
  split_ifs <;> omega

theorem wing_internal (d : Side) {n : ℕ} (j : Cut n) :
    let p := indices (Tile.wing (d:=d) j)
    p.a + 2 ≤ p.b ∧ p.b + 2 ≤ p.c ∧ p.c + 2 ≤ 2*n+3 := by
  obtain ⟨a,b,c⟩ := order j
  exact ⟨separated_reps d a (b.le.trans c),separated_reps d b c,
    Nat.add_le_add_right ((bound d n (stop j)).trans (limits d n).2) 2⟩

theorem bar_terminal (d : Side) {n : ℕ} (j : Fin n) :
    let p := indices (Tile.bar (d:=d) j)
    p.b = p.a + 1 ∧ (p.c = p.b + 1 ∨ d = .left ∧ j.val + 1 = n ∧ p.c = p.b + 2) := by
  have := j.isLt
  simp only [indices,rep,true_and]
  split
  · omega
  cases d <;> simp [upper] <;> omega

#print axioms wing_internal
#print axioms bar_terminal
end TriangleTree.Book.Clear.Order.Layout
