import SolverFanTags

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 375000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {z : |δ| ≤ 3} {F : CutBook I} {v : Blade I → ℝ} {i j : Tag I}

namespace CutBook

theorem same_label
    (a : ∀ x y : Tile .left (Fintype.card (A I)),
      vertices (face F.left x) ⊆ vertices (face F.left y) → y = x)
    (b : ∀ x y : Tile .right (Fintype.card (B I)),
      vertices (face F.right x) ⊆ vertices (face F.right y) → y = x)
    (eq : slot I i = slot I j)
    (p : vertices (F.placed S T z v θ i) ⊆ vertices (F.placed S T z v θ j)) :
    j = i := by
  have m := material_subset eq p
  have lab (x : Piece I) : slot I (tag I x) = pieceKey I x := by
    rcases x with (i|j)|(x|y)
    · rfl
    · rfl
    · exact (F.leftName S T z x).2
    exact (F.rightName S T z y).2
  clear p
  obtain ⟨x,rfl⟩ := named i
  obtain ⟨y,rfl⟩ := named j
  rw [lab,lab] at eq
  rcases x with (⟨i,u⟩|⟨i,u⟩)|(x|x) <;>
    rcases y with (⟨j,w⟩|⟨j,w⟩)|(y|y) <;>
    simp [pieceKey] at eq
  · subst j
    rw [(F.rowTag S T z _).1,(F.rowTag S T z _).1] at m
    have e : w = u := (rowTrim S T z i (F.rows i)).unique m
    subst w
    rfl
  · subst j
    rw [(F.colTag S T z _).1,(F.colTag S T z _).1] at m
    have e : w = u := (colTrim S T z i (F.cols i)).unique m
    subst w
    rfl
  · rw [(F.leftName S T z x).1,(F.leftName S T z y).1] at m
    rw [a _ _ m]
  rw [(F.rightName S T z x).1,(F.rightName S T z y).1] at m
  rw [b _ _ m]

#print axioms same_label
end CutBook
end TriangleTree.Book.Output
