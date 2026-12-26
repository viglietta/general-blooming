import SolverTreeFreeSides
import SolverTreeCensus
import SolverTreeRays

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

theorem uses_page (i : BorderL I) (b : Bool) :
    leftID I (endpoint (Border.left i) b) ∈ words I (.inr (.inl (portL I i).2)) := by
  have e : (Border.left i).val = sideL I i := by rcases i with _|_|(_|_) <;> rfl
  have a := free_left I i
  rw [← e] at a
  obtain ⟨c,k⟩ := Node.on_edge (left_size I) (Border.left i) a b
  exact ⟨c,congrArg (leftID I) k⟩

theorem uses_pageR (j : BorderR I) (b : Bool) :
    rightID I (endpoint (Border.right j) b) ∈ words I (.inr (.inr (portR I j))) := by
  have e : (Border.right j).val = sideR I j := by rcases j with _|(_|_) <;> rfl
  have a := free_right I j
  rw [← e] at a
  obtain ⟨c,k⟩ := Node.on_edge (right_size I) (Border.right j) a b
  exact ⟨c,congrArg (rightID I) k⟩

theorem on_bridge (b : Bool) : bridgeIDs I b ∈ ids I (rear I).root := by
  rw [rear_name,on_label]
  obtain ⟨c,k⟩ := Node.on_edge (right_size I)
    (Border.bridge (Fintype.card (B I))) (seam I) b
  exact ⟨c,congrArg (rightID I) k⟩

theorem on_rim (p : Outer I) (b : Bool) : rimIDs I p b ∈ ids I (select I p).2 := by
  unfold select
  simp only [on_tag]
  rcases p with ((⟨i,j⟩|⟨i,j⟩)|i|i)|i|i
  · obtain ⟨c,g⟩ := Node.first_edge (n:=rowTurns i) j b
    exact ⟨c,congrArg (rowID I i) g⟩
  · obtain ⟨c,g⟩ := Node.first_edge (n:=colTurns i) j b
    exact ⟨c,congrArg (colID I i) g⟩
  · obtain ⟨c,g⟩ := Node.last_edge (n:=rowTurns i) b
    exact ⟨c,congrArg (rowID I i) g⟩
  · obtain ⟨c,g⟩ := Node.last_edge (n:=colTurns i) b
    exact ⟨c,congrArg (colID I i) g⟩
  · exact uses_page I i b
  exact uses_pageR I i b

#print axioms on_rim
#print axioms on_bridge
end Cover
end
end TriangleTree.Growth
