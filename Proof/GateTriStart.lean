import GateTriPaired
import GateTriStars
import GateTriNet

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

variable {α : Type} [Fintype α] {D : Data α} {u : Site I → Point}
    {σ : α ≃ Skin I}

omit [Fintype α] in
theorem site_used (x : Site I) : ∃ a, x ∈ faceSet I a := by
  obtain ⟨r,x⟩ := x
  obtain ⟨a,h⟩ := (halfframe I).uses x
  exact ⟨cap I r a,(at_cap I r a r x).mpr ⟨rfl,h⟩⟩

theorem node_image (t : ∀ i, starts D i = u '' faceSet I (σ i)) :
    nodes D = Finset.univ.image u := by
  ext p
  simp only [nodes,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,_,w⟩ :=
      (show p ∈ u '' faceSet I (σ i) by rw [←t,initial]; exact h)
    exact ⟨x,w⟩
  rintro ⟨x,rfl⟩
  obtain ⟨a,h⟩ := site_used I x
  refine ⟨σ.symm a,?_⟩
  change u x ∈ (corners D (σ.symm a) : Set Point)
  rw [←initial,t,σ.apply_symm_apply]
  exact mem_image_of_mem _ h

theorem edge_image (inj : Function.Injective u) (t : ∀ i, starts D i = u '' faceSet I (σ i)) :
    Balanced D := by
  intro i p q d hp hq
  change p ∈ (corners D i : Set Point) at hp
  change q ∈ (corners D i : Set Point) at hq
  rw [←initial,t] at hp hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  have dx : x ≠ y := fun e => d (congrArg u e)
  refine Eq.trans ?_ (paired I dx (i:=σ i) ⟨hx,hy⟩)
  have mem (j : α) : j ∈ group (starts D) (u x) (u y) ↔ σ j ∈ group (faceSet I) x y := by
    simp only [group,Finset.mem_filter,Finset.mem_univ,true_and,hits,t,inj.mem_set_image]
  refine Finset.card_bij (fun j _ => σ j) (fun j hj => (mem j).mp hj)
    (fun _ _ _ _ e => σ.injective e) ?_
  intro j hj
  exact ⟨σ.symm j,(mem _).mpr (by rwa [σ.apply_symm_apply]),σ.apply_symm_apply _⟩

theorem sphere_image (inj : Function.Injective u) (t : ∀ i, starts D i = u '' faceSet I (σ i))
    (g : Drawing.Genuine D) : Sphere D := by
  apply surface (edge_image I inj t) g
  rw [node_image I t,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_congr σ,Cover.size]
  unfold Site
  rw [Fintype.card_prod,Fintype.card_bool,census]
  omega

#print axioms sphere_image
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
