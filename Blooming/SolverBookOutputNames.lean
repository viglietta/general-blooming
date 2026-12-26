import SolverBookOutputSurface

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 512
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ} {z : |δ| ≤ 3}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open Clear.Order.Layout (Tags encode decode_encode encode_decode)

abbrev Piece (I : SingleCut.Instance k) := Fans I ⊕
  (Tile .left (Fintype.card (A I)) ⊕ Tile .right (Fintype.card (B I)))

def leftTag (I : SingleCut.Instance k) : Tags (Fintype.card (A I)) → Tag I
  | .inl none => .inl (.inr (.inl false))
  | .inl (some j) => .inl (.inr (.inr (.inl j)))
  | .inr i => .inr (.inl i)

def rightTag (I : SingleCut.Instance k) : Tags (Fintype.card (B I)) → Tag I
  | .inl none => .inl (.inr (.inl true))
  | .inl (some j) => .inl (.inr (.inr (.inr j)))
  | .inr i => .inr (.inr i)

def tag (I : SingleCut.Instance k) : Piece I → Tag I
  | .inl i => .inl (.inl i)
  | .inr (.inl i) => leftTag I (encode i)
  | .inr (.inr j) => rightTag I (encode j)

def piece (I : SingleCut.Instance k) : Tag I → Piece I
  | .inl (.inl i) => .inl i
  | .inl (.inr (.inl false)) => .inr (.inl (spine .left _))
  | .inl (.inr (.inl true)) => .inr (.inr (spine .right _))
  | .inl (.inr (.inr (.inl i))) => .inr (.inl (.wing i))
  | .inl (.inr (.inr (.inr j))) => .inr (.inr (.wing j))
  | .inr (.inl i) => .inr (.inl (decode .left (.inr i)))
  | .inr (.inr j) => .inr (.inr (decode .right (.inr j)))

def numbering (I : SingleCut.Instance k) : Tag I ≃ Piece I where
  toFun := piece I
  invFun := tag I
  left_inv := by
    rintro ((i|(b|(i|j)))|(i|j))
    · rfl
    · cases b <;> simp [piece,tag,spine,encode,leftTag,rightTag]
    · rfl
    · rfl
    · simp only [piece,tag,encode_decode,leftTag]
    simp only [piece,tag,encode_decode,rightTag]
  right_inv := by
    rintro (i|(i|j))
    · rfl
    · have a (u : Tags (Fintype.card (A I))) :
          piece I (leftTag I u) = .inr (.inl (decode .left u)) := by
        rcases u with (_|x)|y <;> rfl
      rw [tag,a,decode_encode]
    have a (u : Tags (Fintype.card (B I))) :
        piece I (rightTag I u) = .inr (.inr (decode .right u)) := by
      rcases u with (_|x)|y <;> rfl
    rw [tag,a,decode_encode]

#print axioms numbering
end TriangleTree.Book.Output
