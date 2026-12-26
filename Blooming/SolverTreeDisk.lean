import SolverTreeSeam
import SolverTreeDiagonals
import SolverTreeMounts
import SolverTreeUsed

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

theorem all_steps (i j : Board I) (w : (front I).step i j) :
    edge (words I (parts I i)) (words I (parts I j)) := by
  revert i j
  apply Rooted.on_join
  · apply Rooted.on_mount
    · exact page_step I
    · exact row_step I
    exact row_edge I
  · apply Rooted.on_mount
    · exact page_stepR I
    · exact col_step I
    exact col_edge I
  exact seamID I

theorem halfframe : Frame (drawing I) (ids I) := by
  refine ⟨proper I,used I,?_⟩
  intro i j
  obtain ⟨p,rfl⟩ := (labels I).surjective i
  obtain ⟨q,rfl⟩ := (labels I).surjective j
  rw [on_label,on_label,drawing,Rooted.renamed]
  exact all_steps I p q

def half : Patch (Tag I) (Identifier I) := (halfframe I).patch (census I).ge

#print axioms halfframe
#print axioms half
end Cover
end
end TriangleTree.Growth
