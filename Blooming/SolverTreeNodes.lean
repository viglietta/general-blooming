import SolverTreeBoundary
import SolverFanBallEnds
import SolverTreePair

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Jacket Book.Jacket.Casing
open Blade.Joint (Corner)
open Book.Clear.Order.Layout
open SaddleKin (Side)
open Fill (hubs index index_value rays)
namespace Node
variable {d : Side} {n : ℕ} {α : Type}

abbrev array (h : 0 < n) (i : Tile d n) := node (hubs d h) i

theorem page (h : 0 < n) {i : Tile d n} {v : ℕ} (a : v ∈ Page.vertices i) :
    v ≤ 2*n+3 ∧ index (2*n+3) v ∈ range (array h i) := by
  obtain ⟨x,y,z⟩ := valid h i
  simp only [Page.vertices,mem_insert_iff,mem_singleton_iff] at a
  rcases a with rfl|rfl|rfl
  · exact ⟨by omega,.apex,rfl⟩
  · exact ⟨by omega,.lo,rfl⟩
  exact ⟨by omega,.hi,rfl⟩

theorem shared (h : 0 < n) {i j : Tile d n} (a : (Page.ordered d h).step i j) :
    edge (range (array h i)) (range (array h j)) := by
  obtain ⟨b,rfl⟩ := a
  obtain ⟨x,y,z,c,t⟩ := (Page.patch d h).hinge _ b
  obtain ⟨px,m⟩ := page (i:=i) h c.1
  obtain ⟨py,q⟩ := page (i:=i) h t.1
  refine ⟨_,_,?_,⟨m,(page h c.2).2⟩,q,(page h t.2).2⟩
  intro e
  have k := congrArg Fin.val e
  rw [index_value px,index_value py] at k
  exact z k

theorem on_edge (h : 0 < n) {i : Tile d n} (v : Fin (2*n+3+1))
    (a : Page.includes i v.val) (b : Bool) : endpoint v b ∈ range (array h i) := by
  have g : index (2*n+3) v.val = v := Fin.ext (index_value (by omega))
  cases b
  · exact g ▸ (page h a.1).2
  have e : index (2*n+3) (Page.next n v.val) = v + 1 := by
    unfold Page.next
    split
    next z =>
      rw [z] at g
      rw [Fill.index_wrap,g]
    next z => rw [Fill.index_step (by omega),g]
  change v+1 ∈ _
  rw [← e]
  exact (page h a.2).2

#print axioms on_edge
#print axioms shared
end Node
end
end TriangleTree.Growth
