import SolverTreeDisk
import SolverTreeTie
import SolverFanBallCut

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book Book.Clear.Order.Layout Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open Book.Jacket Book.Jacket.Casing
open Blade.Joint (Corner)
open Fill (hubs index index_value rays)
namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

theorem fit : Rim.Fit (drawing I) (rear I) (select I) (ids I) (edgeIDs I) (bridgeIDs I) :=
  ⟨halfframe I,identical I,edgeIDs_inj I,bridgeIDs_inj I,
    fun p _ => on_rim I p _,on_bridge I⟩

def net : Patch (Skin I) (Casing.Cut I) := (fit I).patch (census I)

theorem topology : (net I).toRooted = hinges I := rfl

theorem actual (i : Skin I) : (net I).corners i = range (cutIDs I i) :=
  (cut_range I i).symm

theorem pins (x : Casing.Cut I) (i j : Skin I)
    (a : x ∈ range (cutIDs I i)) (b : x ∈ range (cutIDs I j)) :
    ReflTransGen (fun l r => (hinges I).adj l r ∧
      x ∈ range (cutIDs I l) ∩ range (cutIDs I r)) i j := by
  simp only [← actual I] at a b ⊢
  exact (net I).linked _ _ a b

theorem joint (i j : Skin I) (e : (hinges I).step i j) :
    edge (range (cutIDs I i)) (range (cutIDs I j)) := by
  rw [cut_range,cut_range]
  exact (fit I).frame.shared i j e

#print axioms net
#print axioms pins
#print axioms joint
end Cover
end
end TriangleTree.Growth
