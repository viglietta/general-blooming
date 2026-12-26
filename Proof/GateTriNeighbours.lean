import GateTriDegree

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
open TriangleTree.Blade.Joint (starts)
variable {α : Type} [Fintype α] {D : Data α} {i j k : α} {p q : Point}

omit [Fintype α] in
theorem initial (D : Data α) (i : α) : starts D i = (corners D i : Set Point) := by
  rw [corners,Finset.coe_image]
  rfl

omit [Fintype α] in
theorem three_folded (g : Drawing.Genuine D) (i : α) : (corners D i).card = 3 := by
  obtain ⟨x,y,z,a,b,c,e⟩ := g.three i
  have t : corners D i = {x,y,z} := by
    apply Finset.coe_injective
    rw [←initial,e]
    simp
  rw [t]
  simp [a,b,c]

omit [Fintype α] in
theorem another (h : joint D i j) (p : Point) :
    ∃ q, p ≠ q ∧ q ∈ corners D i ∧ q ∈ corners D j := by
  obtain ⟨x,hx,y,hy,d⟩ := Finset.one_lt_card.mp h.2
  by_cases e : p = x
  · exact ⟨y,e ▸ d,Finset.mem_inter.mp hy⟩
  exact ⟨x,e,Finset.mem_inter.mp hx⟩

def Balanced (D : Data α) :=
  ∀ (i : α) p q, p ≠ q → p ∈ corners D i → q ∈ corners D i →
    (group (starts D) p q).card = 2

theorem neighbours (h : Balanced D) (d : p ≠ q) (a : p ∈ corners D i) (b : q ∈ corners D i) :
    ∃ j, j ≠ i ∧ p ∈ corners D j ∧ q ∈ corners D j ∧
      ∀ k, k ≠ i → p ∈ corners D k → q ∈ corners D k → k = j := by
  let z := (group (starts D) p q).erase i
  have e (l : α) : l ∈ z ↔ l ≠ i ∧ p ∈ corners D l ∧ q ∈ corners D l := by
    simp only [z,group,hits,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and,
      initial,Finset.mem_coe]
  have v : i ∈ group (starts D) p q := by
    simp [group,hits,initial,a,b]
  have w : z.card = 1 := by
    rw [show z = (group (starts D) p q).erase i from rfl,
      Finset.card_erase_of_mem v,h i p q d a b]
  obtain ⟨j,f⟩ := Finset.card_eq_one.mp w
  obtain ⟨n,t,u⟩ := (e j).mp (by rw [f]; exact Finset.mem_singleton_self j)
  refine ⟨j,n,t,u,fun k l m r => ?_⟩
  have b := (e k).mpr ⟨l,m,r⟩
  rwa [f,Finset.mem_singleton] at b

theorem equal_joint (h : Balanced D) (m : joint D i j) (v : joint D i k)
    (a : common D i j = common D i k) : j = k := by
  obtain ⟨p,b,q,c,d⟩ := Finset.one_lt_card.mp m.2
  obtain ⟨x,y⟩ := Finset.mem_inter.mp b
  obtain ⟨g,t⟩ := Finset.mem_inter.mp c
  obtain ⟨u,_,_,_,e⟩ := neighbours h d x g
  rw [a] at b c
  exact (e j m.1.symm y t).trans (e k v.1.symm (Finset.mem_inter.mp b).2 (Finset.mem_inter.mp c).2).symm

end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
