import DividerSpineSeam
import DividerSpineTile

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine
open DividerTree (Support)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
    (q : Blade I → ℝ)

def supportHead : (p : Support (groups I)) → (Z.baseSheet S p).outline.Vertex
  | none => (Z.spare_corners S).choose
  | some (false,i) =>
    let e := (left_seam (Z.rowCuts S) (Z.colCuts S) i
      (Z.baseSheet S (DividerSpine.before false i)).outline
      (Z.baseSheet S (some (false,i))).outline).2
    (Z.baseSheet S (some (false,i))).outline.next e.choose
  | some (true,i) =>
    (right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i
      (Z.baseSheet S (DividerSpine.before true i)).outline
      (Z.baseSheet S (some (true,i))).outline).2.choose

def rawHead : (t : Tile I) → (Z.sheet S q t).outline.Vertex
  | .inl p => Z.supportHead S p
  | .inr (.inl l) => ((Z.board S).bladeL l).edge
  | .inr (.inr k) => ((Z.board S).bladeR k).edge

#print axioms rawHead
end FreeNet.Distributed.Twelve.Scheme
