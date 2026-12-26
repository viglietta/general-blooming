import SolverFanBallIDs

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} (I : SingleCut.Instance k)

def endpoint {n : ℕ} (i : Fin (n+1)) (b : Bool) : Fin (n+1) :=
  if b then i+1 else i

def rimIDs : Outer I → Bool → Identifier I
  | .inl (.inl (.inl i)) => rowID I i.1 ∘ endpoint (Border.turn i.2)
  | .inl (.inl (.inr j)) => colID I j.1 ∘ endpoint (Border.turn j.2)
  | .inl (.inr (.inl i)) => rowID I i ∘ endpoint (Fin.last _)
  | .inl (.inr (.inr j)) => colID I j ∘ endpoint (Fin.last _)
  | .inr (.inl i) => leftID I ∘ endpoint (Border.left i)
  | .inr (.inr j) => rightID I ∘ endpoint (Border.right j)

def edgeIDs (p : Outer I) (b : Bool) :=
  rimIDs I p (if (select I p).1 then !b else b)

def bridgeIDs := rightID I ∘ endpoint (Border.bridge (Fintype.card (B I)))

#print axioms edgeIDs
#print axioms bridgeIDs
end Casing
end TriangleTree.Book.Jacket
