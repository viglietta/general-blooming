import GateTriLayer

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
variable {k : ℕ} (I : SingleCut.Instance k)

theorem flat_each (p : Wall I) (r : Bool) {x y : Identifier I} (d : x ≠ y) :
    (if hits (faceSet I) (r,x) (r,y) (wall I p 0) then 1 else 0) +
    (if hits (faceSet I) (r,x) (r,y) (wall I p 1) then 1 else 0) =
      if hits (rims I) x y p then 1 else 0 := by
  simp only [hits,bottom_wall,top_wall,(wall_ends I p).2,Set.mem_insert_iff,Set.mem_singleton_iff,
    Prod.mk.injEq]
  cases r <;> cases mounted I p <;> simp
  all_goals
    (try split_ifs) <;> first | rfl | grind

theorem upright_each (p : Wall I) (r : Bool) (x : Identifier I) :
    (if hits (faceSet I) (r,x) (!r,x) (wall I p 0) then 1 else 0) +
    (if hits (faceSet I) (r,x) (!r,x) (wall I p 1) then 1 else 0) =
      if x ∈ rims I p then 1 else 0 := by
  have w := (wall_ends I p).1
  simp only [hits,bottom_wall,top_wall,(wall_ends I p).2,Set.mem_insert_iff,Set.mem_singleton_iff,
    Prod.mk.injEq]
  cases r <;> cases mounted I p <;> simp
  all_goals
    split_ifs <;> first | rfl | grind

theorem across_each (p : Wall I) (r : Bool) {x y : Identifier I} (d : x ≠ y) :
    hits (faceSet I) (r,x) (!r,y) (wall I p 0) ↔
    hits (faceSet I) (r,x) (!r,y) (wall I p 1) := by
  simp only [hits,bottom_wall,top_wall,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
  cases r <;> cases mounted I p <;> simp <;> grind

theorem projected (p : Wall I) (r : Bool) {x y : Identifier I}
    (e : hits (faceSet I) (r,x) (!r,y) (wall I p 0)) : hits (rims I) x y p := by
  simp only [hits,bottom_wall,(wall_ends I p).2,Set.mem_insert_iff,Set.mem_singleton_iff,
    Prod.mk.injEq] at e ⊢
  grind

end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
