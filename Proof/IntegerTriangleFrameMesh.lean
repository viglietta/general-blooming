import IntegerTriangleFramePhysical
import LiteralMembership
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open SaddleShell FiniteDrawing Set
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 510000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.EffectivePlane (lift)
open TriangleTree.Blade.Joint (Corner)
open ExplicitFile (realVec make Mesh common)
open ContinuousBlooming.Drawings

namespace Frame
variable {α : Type} [Fintype α] (U : Frame) (f g : α → Face)
    (x y : α → Corner → ExplicitFile.Triple)

def sample (i : α) (c : Corner) : ExplicitFile.Entry := (x i c,y i c)

def pairedMesh : Mesh :=
  List.ofFn fun i : Fin (Fintype.card α) =>
    let j := (Fintype.equivFin α).symm i
    [sample x y j .apex,sample x y j .lo,sample x y j .hi]

def enlarged (M : Mesh) : Frame :=
  U.thenMap (dilation (c:=(common M:ℝ)) (by exact_mod_cast (ExplicitFile.writer M).1))

theorem entry {M : Mesh} {u : ExplicitFile.Triple} {p : Point} (w : lift u = U.f p) :
    realVec (common M) u = (U.enlarged M).f p := by
  change realVec (common M) u = (common M:ℝ) • U.f p
  rw [← w]
  rfl

def encodes (f : α → Face) (x : α → Corner → ExplicitFile.Triple) :=
  ∀ i c, lift (x i c) = U.f (c.get (f i))

theorem decoding (a : U.encodes f x) (b : U.encodes g y) :
    let M := pairedMesh x y
    let V := U.enlarged M
    decodeRows (make M) = List.ofFn fun i : Fin (Fintype.card α) =>
      let j := (Fintype.equivFin α).symm i
      Output.row (V.transform (f j)) (V.transform (g j)) := by
  intro M V
  rw [decodeRows,(ExplicitFile.writer M).2.2.2]
  have l (i c) : realVec (common M) (x i c) = V.f (c.get (f i)) := U.entry (a i c)
  have h (i c) : realVec (common M) (y i c) = V.f (c.get (g i)) := U.entry (b i c)
  change (pairedMesh x y).map _ = _
  rw [pairedMesh,List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply,List.map_cons,List.map_nil,sample,l,h]
  rfl

def matrix (V : Frame) (f g : α → Face) : Paired.Matrix :=
    List.ofFn fun i : Fin (Fintype.card α) =>
      let j := (Fintype.equivFin α).symm i
      Output.row (V.transform (f j)) (V.transform (g j))

theorem reindexed (L : Paired.Matrix) (h : L = U.matrix f g) :
    Nonempty (Same (Paired.contents L) (U.rows (Output.data f g))) := by
  subst L
  refine ⟨⟨(finCongr (by simp [matrix])).trans (Fintype.equivFin α).symm,?_⟩⟩
  intro i
  unfold Paired.contents
  unfold matrix at i ⊢
  rw [List.get_eq_getElem,List.getElem_ofFn]
  simp only [rows,Output.data,
    Output.row,transform,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,
    pair]
  rfl

theorem allThree (p : Binary.File) (h : decodeRows p = U.matrix f g)
    (a : ∀ i, 0 < Spine.size (f i)) (b : ∀ i, 0 < Spine.size (g i)) :
    Output.triangular p := by
  intro l m
  have k : l.map Binary.coords ∈ decodeRows p :=
    List.mem_map_of_mem (f:=List.map Binary.coords) m
  rw [h,matrix,List.mem_ofFn] at k
  obtain ⟨i,e⟩ := k
  exact Output.exact_three (U.proper (a _)) (U.proper (b _)) e.symm

theorem raw (M : Mesh) (r : ContactPolicy) (s : Bool) :
    Integer.language r s (Integer.code (Integer.ofMesh M)) ↔
    ExplicitFile.feasible (Paired.contents (decodeRows (make M))) r s := by
  rw [← Paired.decoder (ExplicitFile.writer M).2.1,Occurrence.Affine.onWord_iff]
  constructor
  · rintro ⟨g,h,w⟩
    exact ⟨Integer.embed g,h.trans (Integer.code_ofMesh M),w⟩
  rintro ⟨g,e,w⟩
  obtain rfl := Binary.injective e
  refine ⟨Integer.ofMesh M,rfl,?_⟩
  rw [Integer.embed_ofMesh]
  exact w

end Frame
end TriangleTree.Book.Jacket.Repaired
end
