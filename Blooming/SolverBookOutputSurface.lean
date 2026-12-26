import SolverBookOutputLocation
import SolverSampleLayoutCode
import SolverSampleClipSides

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
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 512
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ} {z : |δ| ≤ 3}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

section
variable (J : SingleCut.Instance k)

abbrev RowEdge := Fin (Fintype.card (A J)) ⊕ Bool
abbrev ColEdge := Fin (Fintype.card (B J)) ⊕ Bool
abbrev Boundary := RowEdge J ⊕ ColEdge J
abbrev Tag := Labels J (Boundary J)

structure CutBook where
  rows : A J → Interval
  cols : B J → Interval
  left : ℕ → Pt
  right : ℕ → Pt
end

def slot (I : SingleCut.Instance k) : Tag I → Key I :=
  Sum.elim (component I) (Sum.elim (fun _ => .inl none) (fun _ => .inr none))

namespace CutBook
variable (F : CutBook I) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (z : |δ| ≤ 3)

def main : Body I → Face
  | .inl (.inl i) => (rowTrim S T z i.1 (F.rows i.1)).chain.face i.2
  | .inl (.inr j) => (colTrim S T z j.1 (F.cols j.1)).chain.face j.2
  | .inr (.inl false) => face F.left (spine .left (Fintype.card (A I)))
  | .inr (.inl true) => face F.right (spine .right (Fintype.card (B I)))
  | .inr (.inr (.inl i)) => face F.left (.wing (d:=.left) i)
  | .inr (.inr (.inr j)) => face F.right (.wing (d:=.right) j)

def edge : Boundary I → Face
  | .inl i => face F.left (decode .left (.inr i))
  | .inr j => face F.right (decode .right (.inr j))

def material : Tag I → Face := Sum.elim (F.main S T z) F.edge

def placed (v : Blade I → ℝ) (θ : ℝ) (i : Tag I) :=
  transport (ambient S T v θ (slot I i)) (F.material S T z i)

def start (t : ℝ) := F.placed S T z (Front.dial r (home I)) (first S T t)
def stop := F.placed S T z (finish S T) Real.pi
end CutBook
end TriangleTree.Book.Output
