import SolverSampleLayoutFaces

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

variable {Y : Type} {hull seam : Set Pt} {bars : Y → Set Pt}
    (u : ℕ → Pt) (h : 0 < n)

include h in
theorem within (x : Tile d n) :
    vertices (face u x) ⊆ Set.range (corner u n) := by
  rw [labels]
  obtain ⟨a,b,c⟩ := valid h x
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨⟨_,(a.trans b).trans c⟩,rfl⟩
  · exact ⟨⟨_,b.trans c⟩,rfl⟩
  exact ⟨⟨_,c⟩,rfl⟩

theorem listed_bar (i : Fin n) {l : Set Pt} (p : l = {u (2*i.val),u (2*i.val+1)}) :
    Listed (corner u n) l := by
  have := i.isLt
  exact ⟨⟨2*i.val,by omega⟩,⟨2*i.val+1,by omega⟩,Nat.lt_succ_self _,p⟩

theorem listed_seam (d : Side) (n : ℕ) (p : seam = {u (upper d n),u (upper d n+1)}) :
    Listed (corner u n) seam := by
  have := limits d n
  exact ⟨⟨upper d n,by omega⟩,⟨upper d n+1,by omega⟩,Nat.lt_succ_self _,p⟩

structure Geometry (d : Side) (n : ℕ) (hull : Set Pt) : Prop where
  edges : Edges d (corner u n)
  contained : ∀ i, i < 2*n+4 → u i ∈ convexHull ℝ hull

def panel (h : 0 < n) (G : Geometry u d n hull)
    (w : Y → Fin n) (a : ∀ i, bars i = {u (2*(w i).val),u (2*(w i).val+1)})
    (b : seam = {u (upper d n),u (upper d n+1)}) : Panel d hull seam bars where
  size := 2*n+4
  corner := corner u n
  faces := Set.range (face u : Tile d n → Face)
  turns := G.edges
  within i := G.contained _ i.isLt
  labels := by rintro _ ⟨x,rfl⟩; exact within u h x
  mounting i := listed_bar u (w i) (a i)
  spine := listed_seam u d n b
  arcs := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rcases separate x y with e|e|e
    · exact .inl (congrArg (face u) e)
    · exact .inr (.inl (arc u h e))
    exact .inr (.inr (arc u h e))

#print axioms panel
end Layout
end TriangleTree.Book.Clear.Order
