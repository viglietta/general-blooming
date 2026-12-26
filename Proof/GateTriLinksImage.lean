import GateTriLinksWall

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
open TriangleTree.Blade.Joint (starts)

theorem leave_cap (t : Tag I) (l : Bool) {r : Bool} {x : Identifier I}
    (h : (r,x) ∈ faceSet I (cap I l t)) : Found I (cap I l t) r x := by
  obtain ⟨rfl,a⟩ := (at_cap I _ _ _ _).mp h
  exact ⟨t,a,.refl⟩

theorem to_cap (i : Skin I) {r : Bool} {x : Identifier I}
    (h : (r,x) ∈ faceSet I i) : Found I i r x := by
  rcases i with ((i|j)|i)|⟨p,j⟩
  · exact leave_cap I i false h
  · exact leave_wall I none j h
  · exact leave_cap I i true h
  exact leave_wall I (some p) j h

theorem around {i j : Skin I} {a : Site I} (u : a ∈ faceSet I i) (v : a ∈ faceSet I j) :
    Journey (faceSet I) a i j := by
  obtain ⟨r,x⟩ := a
  obtain ⟨s,c,w⟩ := to_cap I i u
  obtain ⟨t,d,z⟩ := to_cap I j v
  exact w.trans ((cap_walk I r c d).trans (retreat z))

variable {α : Type} {D : Data α} {u : Site I → Point} {σ : α ≃ Skin I}

def hop (D : Data α) (p : Point) (i j : α) :=
  joint D i j ∧ p ∈ corners D i ∧ p ∈ corners D j

theorem converted (inj : Function.Injective u) (t : ∀ i, starts D i = u '' faceSet I (σ i))
    {a : Site I} {i j : Skin I} (w : Journey (faceSet I) a i j) :
    ReflTransGen (hop D (u a)) (σ.symm i) (σ.symm j) := by
  have e (i : Skin I) (p : Site I) (h : p ∈ faceSet I i) : u p ∈ corners D (σ.symm i) := by
    change u p ∈ (corners D (σ.symm i) : Set Point)
    rw [←initial,t,σ.apply_symm_apply]
    exact mem_image_of_mem _ h
  induction w with
  | refl => exact .refl
  | @tail j k _ h ih =>
    by_cases d : j = k
    · rwa [←d]
    obtain ⟨⟨b,c⟩,y,z,l,⟨g,r⟩,s,v⟩ := h
    exact .tail ih ⟨⟨σ.symm.injective.ne d,Finset.one_lt_card.mpr ⟨u y,Finset.mem_inter.mpr
      ⟨e _ _ g,e _ _ r⟩,u z,Finset.mem_inter.mpr ⟨e _ _ s,e _ _ v⟩,inj.ne l⟩⟩,e _ _ b,e _ _ c⟩

theorem links_image (inj : Function.Injective u) (t : ∀ i, starts D i = u '' faceSet I (σ i)) :
    Links D := by
  intro i j p hp hq
  change p ∈ (corners D i : Set Point) at hp
  change p ∈ (corners D j : Set Point) at hq
  rw [←initial,t] at hp hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,q⟩ := hq
  obtain rfl := inj q
  have e := converted I inj t (around I hx hy)
  rw [σ.symm_apply_apply,σ.symm_apply_apply] at e
  exact e

#print axioms links_image
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
