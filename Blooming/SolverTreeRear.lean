import SolverTreeCover
import SolverTreeReverse
import SolverTreeView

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

namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

def connector : Board I := .inr (.inl (Page.middle _))
def bridge : Board I := .inr (.inl (Page.endcap _))

theorem first_edge : (front I).step (connector I) (.inr (right I).root) := by
  apply ((left I).join_right (right I) (left I).root _ _).mpr
  exact ((Page.ordered .right (right_size I)).mount_main
    (fun i : B I => Rooted.line (colTurns i)) (fun i => Tile.bar (orderR I i)) _ _).mpr
      (Page.mid_edge (right_size I))

theorem next_edge : (front I).step (bridge I) (connector I) := by
  apply ((left I).join_right (right I) (left I).root _ _).mpr
  exact ((Page.ordered .right (right_size I)).mount_main
    (fun i : B I => Rooted.line (colTurns i)) (fun i => Tile.bar (orderR I i)) _ _).mpr
      (Page.end_edge (right_size I))

def reroot : (front I).View (bridge I) :=
  (((front I).start.move (.inl (front_link I))).move
    (.inl (first_edge I))).move (.inl (next_edge I))

def rear : Rooted (Tag I) := (reroot I).tree.rename (labels I)

theorem identical (i j : Tag I) : (rear I).adj i j ↔ (drawing I).adj i j := by
  obtain ⟨x,rfl⟩ := (labels I).surjective i
  obtain ⟨y,rfl⟩ := (labels I).surjective j
  simp only [rear,drawing,Rooted.adj,Rooted.renamed]
  exact (reroot I).same x y

theorem rear_name : (rear I).root = labels I (bridge I) :=
  congrArg (labels I) (reroot I).focus

theorem low (i : Board I) :
    (reroot I).tree.rank i ≤ (front I).rank i + 3 := by
  let a := (front I).start
  let b := a.move (.inl (front_link I))
  let c := b.move (.inl (first_edge I))
  have u : b.tree.rank i ≤ (front I).rank i + 1 := a.bound (.inl (front_link I)) i
  have v : c.tree.rank i ≤ b.tree.rank i + 1 := b.bound (.inl (first_edge I)) i
  have w : (reroot I).tree.rank i ≤ c.tree.rank i + 1 := c.bound (.inl (next_edge I)) i
  omega

#print axioms identical
#print axioms low
end Cover
end
end TriangleTree.Growth
