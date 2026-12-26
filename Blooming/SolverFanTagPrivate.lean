import SolverFanTagSlots
import SolverSampleLayoutProper
import SolverSampleLayoutBuild
import SolverFanInteriorMeet
import SolverBookStable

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

open Clear.Order.Layout (PinsL PinsR build realized)
open TriangleTree.Blade.Joint (PrivateInteriors)
theorem starts_data {ι : Type} (f g : ι → Face) (j : ι) :
    TriangleTree.Blade.Joint.starts (data f g) j = vertices (f j) := by
  ext p
  simp [TriangleTree.Blade.Joint.starts,data,row,vertices]

namespace CutBook
variable {e : Interval}

theorem placed_proper (a : PinsL S T z e F.rows F.left)
    (b : PinsR S T z e F.cols F.right) (i : Tag I) :
    0 < Spine.size (F.placed S T z v θ i) :=
  proper_of_tiles
    (Clear.Order.Layout.proper (long_chain (leftChain (K:=I) S)) a.geometry)
    (Clear.Order.Layout.proper (long_chain (rightChain (K:=I) T)) b.geometry) i

theorem interior (a : PinsL S T z e F.rows F.left)
    (b : PinsR S T z e F.cols F.right)
    (key : ∀ i j, 0 < Spine.size (F.placed S T z v θ i) →
      vertices (F.placed S T z v θ i) ⊆ vertices (F.placed S T z v θ j) →
      slot I i = slot I j)
    (meet : ∀ i j, convexHull ℝ (vertices (F.placed S T z v θ i)) ∩
      convexHull ℝ (vertices (F.placed S T z v θ j)) ⊆
      convexHull ℝ (vertices (F.placed S T z v θ i) ∩ vertices (F.placed S T z v θ j)))
    (g : Tag I → Face) :
    PrivateInteriors (data (F.placed S T z v θ) g) id (F.placed S T z v θ) := by
  have good := placed_proper (v:=v) (θ:=θ) (F:=F) a b
  refine TriangleTree.Blade.Joint.private_of_meet good ?_ ?_
  · intro i j
    rw [polygon_data,starts_data]
    exact meet _ _
  intro i j m
  rw [starts_data] at m
  exact same_label
    (fun _ _ => Clear.Order.Layout.unique (long_chain (leftChain (K:=I) S)) a.geometry)
    (fun _ _ => Clear.Order.Layout.unique (long_chain (rightChain (K:=I) T)) b.geometry)
    (key i j (good i) m) m
end CutBook

theorem built_proper (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (z : |δ| ≤ 3) (t : ℝ) :
    (∀ i, 0 < Spine.size ((build I S T).start S T z t i)) ∧
      (∀ i, 0 < Spine.size ((build I S T).stop S T z i)) := by
  have p := realized I S T z
  exact ⟨CutBook.placed_proper (F:=build I S T) p.rows p.cols,
    CutBook.placed_proper (F:=build I S T) p.rows p.cols⟩

#print axioms CutBook.interior
#print axioms built_proper
end TriangleTree.Book.Output
