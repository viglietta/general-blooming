import IntegerTriangleFramePhysical
import LiteralMembership
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open TriangleTree.Book.Jacket.Repaired (Frame)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem orthogonal {x y p q : Point} (a : sqDist x p = sqDist x q) (b : sqDist y p = sqDist y q) :
    Crease.dot3 (y - x) (Crease.sub3 p q) = 0 := by
  simp only [sqDist,Crease.dot3,Crease.sub3,Prod.fst_sub,Prod.snd_sub] at a b ⊢
  linarith

theorem distinct_planes {α : Type} {F : Data α} (g : Drawing.Genuine F) {i j : α} (d : i ≠ j) :
    ¬ PlanarFace (polygon F i ∪ polygon F j) := by
  rintro ⟨p,q,n,l⟩
  obtain ⟨x,a,y,b,z,c,w,r,h⟩ := g.noncoplanar _ _ d
  have X := l x (Or.inl (subset_convexHull ℝ _ a))
  have Y := l y (Or.inl (subset_convexHull ℝ _ b))
  have Z := l z (Or.inl (subset_convexHull ℝ _ c))
  have W := l w (Or.inr (subset_convexHull ℝ _ r))
  exact n (Crease.basis_test h (orthogonal X Y) (orthogonal X Z) (orthogonal X W))

theorem unpack (p : Binary.File) :
    Nonempty (Same (Binary.data p) (Paired.contents (decodeRows p))) := by
  refine ⟨⟨finCongr (by simp [decodeRows]),?_⟩⟩
  intro i
  simp only [Binary.data,Binary.row,Paired.contents,List.get_eq_getElem,decodeRows,List.getElem_map]
  rfl

theorem raw_endpoints {p : Binary.File} (a : Drawing.Endpoints (Paired.contents (decodeRows p))) :
    Drawing.Endpoints (Binary.data p) := by
  obtain ⟨s⟩ := unpack p
  exact Frame.reindexEndpoints s a

theorem three {f : File} (h : Book.Output.triangular (embed f)) :
    ∀ l ∈ f, l.length = 3 ∧ l.Nodup ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup := by
  intro l k
  obtain ⟨m,t,u,v⟩ := h _ (List.mem_map_of_mem (f:=List.map entry) k)
  rw [List.length_map] at m
  refine ⟨m,List.Nodup.of_map entry t,List.Nodup.of_map (f:=Binary.point ∘ vectorOf) ?_,
    List.Nodup.of_map (f:=Binary.point ∘ vectorOf) ?_⟩
  · rw [List.map_map] at u ⊢
    exact u
  rw [List.map_map] at v ⊢
  exact v

def solid (f : File) := Binary.data (embed f)

structure Shape (f : File) : Prop where
  rows : ∀ l ∈ f, l.length = 3 ∧ l.Nodup ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup
  triangular : Book.Output.triangular (embed f)
  endpoints : Drawing.Endpoints (solid f)
  ball : Deform.BoundsBall (⋃ i, polygon (solid f) i)
  different : ∀ i j, i ≠ j → ¬ PlanarFace (polygon (solid f) i ∪ polygon (solid f) j)
  connected : ∀ i j, Relation.ReflTransGen (Drawing.adjacent (solid f)) i j
  tree : ∀ h : ℕ → Fin (embed f).length,
    (∀ i, Drawing.adjacent (solid f) (h i) (h (i + 1))) → ∃ i, h i = h (i + 2)

theorem shape_of_endpoints {f : File} (h : Book.Output.triangular (embed f))
    (a : Drawing.Endpoints (Paired.contents (decodeRows (embed f)))) : Shape f := by
  have g := raw_endpoints a
  exact ⟨three h,h,g,g.ball,fun _ _ => distinct_planes g.toGenuine,g.connected,g.acyclic⟩

#print axioms shape_of_endpoints
end ContinuousBlooming.Drawings.Integer.Triangles
end
