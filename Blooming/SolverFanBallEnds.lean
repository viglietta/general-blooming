import SolverFanBallIDInjective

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

theorem endpoint_inj {n : ℕ} (a : 0 < n) (i : Fin (n+1)) :
    Function.Injective (endpoint i) := by
  have d : i ≠ i+1 := by
    intro h
    have k := congrArg Fin.val h
    rw [Fin.val_add_one] at k
    split at k
    · rename_i e
      rw [e,Fin.val_last] at k
      omega
    omega
  rintro (_|_) (_|_) h <;> first | rfl | exact False.elim (d h) | exact False.elim (d.symm h)

theorem rimIDs_inj (p : Outer I) : Function.Injective (rimIDs I p) := by
  rcases p with ((i|j)|(i|j))|(i|j)
  · exact (rowID_inj I i.1).comp (endpoint_inj (n:=rowTurns i.1+2) (by omega) (Border.turn i.2))
  · exact (colID_inj I j.1).comp (endpoint_inj (n:=colTurns j.1+2) (by omega) (Border.turn j.2))
  · exact (rowID_inj I i).comp (endpoint_inj (n:=rowTurns i+2) (by omega) (Fin.last _))
  · exact (colID_inj I j).comp (endpoint_inj (n:=colTurns j+2) (by omega) (Fin.last _))
  · exact (leftID_inj I).comp (endpoint_inj (n:=2*Fintype.card (A I)+3) (by omega) (Border.left i))
  exact (rightID_inj I).comp (endpoint_inj (n:=2*Fintype.card (B I)+3) (by omega) (Border.right j))

theorem edgeIDs_inj (p : Outer I) : Function.Injective (edgeIDs I p) := by
  intro a b e
  unfold edgeIDs at e
  have v := rimIDs_inj I p e
  split at v
  · simpa using congrArg Bool.not v
  exact v

theorem bridgeIDs_inj : Function.Injective (bridgeIDs I) :=
  (rightID_inj I).comp (endpoint_inj (n:=2*Fintype.card (B I)+3) (by omega) (Border.bridge _))

#print axioms edgeIDs_inj
#print axioms bridgeIDs_inj
end Casing
end TriangleTree.Book.Jacket
