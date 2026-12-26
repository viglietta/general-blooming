import GateTriStart
import GateLinks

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

variable {α ι : Type} {s : ι → Set α}

def pickUp (s : ι → Set α) (x : α) (i j : ι) :=
  x ∈ s i ∩ s j ∧ ∃ y z, y ≠ z ∧ y ∈ s i ∩ s j ∧ z ∈ s i ∩ s j

abbrev Journey (s : ι → Set α) (x : α) := ReflTransGen (pickUp s x)

theorem retreat {x : α} {i j : ι} (p : Journey s x i j) : Journey s x j i := by
  refine Rooted.reverse ?_ p
  rintro i j ⟨a,y,z,d,b,c⟩
  exact ⟨⟨a.2,a.1⟩,y,z,d,⟨b.2,b.1⟩,c.2,c.1⟩

theorem pin_step (P : Patch ι α) {i j : ι} (e : P.adj i j) :
    ∃ y z, y ≠ z ∧ y ∈ P.corners i ∩ P.corners j ∧ z ∈ P.corners i ∩ P.corners j := by
  rcases e with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact P.hinge _ h
  rw [inter_comm]
  exact P.hinge _ h

theorem from_patch (P : Patch ι α) {i j : ι} {x : α} (a : x ∈ P.corners i)
    (b : x ∈ P.corners j) : Journey P.corners x i j := by
  have w := P.linked i j a b
  clear a b
  induction w with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨h.2,pin_step P h.1⟩

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
variable {k : ℕ} (I : SingleCut.Instance k)

theorem cap_pair (r : Bool) {x : Identifier I} {i j : Tag I} (e : x ∈ ids I i ∩ ids I j) :
    (r,x) ∈ faceSet I (cap I r i) ∩ faceSet I (cap I r j) :=
    ⟨(at_cap I _ _ _ _).mpr ⟨rfl,e.1⟩,(at_cap I _ _ _ _).mpr ⟨rfl,e.2⟩⟩

theorem cap_walk (r : Bool) {i j : Tag I} {x : Identifier I}
    (a : x ∈ ids I i) (b : x ∈ ids I j) :
    Journey (faceSet I) (r,x) (cap I r i) (cap I r j) := by
  have w : Journey (ids I) x i j := from_patch ((halfframe I).patch (census I).ge) a b
  clear a b
  induction w with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨c,y,z,d,l,m⟩ := h
    exact .tail ih ⟨cap_pair I r c,(r,y),(r,z),fun e => d (Prod.mk.inj e).2,cap_pair I r l,cap_pair I r m⟩

#print axioms cap_walk
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
