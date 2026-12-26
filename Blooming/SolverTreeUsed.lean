import SolverTreeCensus
import SolverTreeCoverage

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

theorem left_used (x : LeftIndex I) : ∃ t, leftID I x ∈ ids I t := by
  obtain ⟨i,c,e⟩ := Node.cover .left (left_size I) x
  refine ⟨tag I (.inr (.inl i)),?_⟩
  rw [on_tag]
  exact ⟨c,congrArg (leftID I) e⟩

theorem right_used (x : RightIndex I) : ∃ t, rightID I x ∈ ids I t := by
  obtain ⟨i,c,e⟩ := Node.cover .right (right_size I) x
  refine ⟨tag I (.inr (.inr i)),?_⟩
  rw [on_tag]
  exact ⟨c,congrArg (rightID I) e⟩

theorem tail_used (j : Fin (2*Fintype.card (B I)+2)) :
    ∃ t, .inr (.inr j) ∈ ids I t := by
  let m := Fintype.card (B I)
  by_cases b : j.val < 2*m
  · have e : rightID I ⟨j.val,by omega⟩ = .inr (.inr j) := by
      simp only [rightID]
      split
      · rfl
      contradiction
    rw [← e]
    exact right_used I _
  let v : RightIndex I := ⟨j.val+2,by omega⟩
  have e : rightID I v = .inr (.inr j) := by
    simp only [rightID,v]
    split_ifs <;> first | omega | rfl
  rw [← e]
  exact right_used I _

theorem used (x : Identifier I) : ∃ t, x ∈ ids I t := by
  rcases x with (⟨i,l⟩|⟨j,l⟩)|x|x
  · refine ⟨tag I (.inl (.inl ⟨i,l⟩)),?_⟩
    rw [on_tag]
    refine ⟨.hi,?_⟩
    change rowID I i (Node.ray l .hi) = _
    simp [rowID,Node.ray_two]
  · refine ⟨tag I (.inl (.inr ⟨j,l⟩)),?_⟩
    rw [on_tag]
    refine ⟨.hi,?_⟩
    change colID I j (Node.ray l .hi) = _
    simp [colID,Node.ray_two]
  · exact left_used I x
  exact tail_used I x

#print axioms used
end Cover
end
end TriangleTree.Growth
