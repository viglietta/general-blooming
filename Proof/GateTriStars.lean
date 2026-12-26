import GateTriNeighbours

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

theorem star_iff (a : p ∈ corners D i) :
    j ∈ star D i p ↔ j ≠ i ∧ p ∈ corners D j ∧
      ∃ q ∈ (corners D i).erase p, q ∈ corners D j := by
  constructor
  · intro h
    obtain ⟨_,e,t⟩ := Finset.mem_filter.mp h
    obtain ⟨q,d,w,z⟩ := another e p
    exact ⟨e.1.symm,t,q,Finset.mem_erase.mpr ⟨d.symm,w⟩,z⟩
  rintro ⟨d,u,q,h,t⟩
  obtain ⟨e,v⟩ := Finset.mem_erase.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨d.symm,Finset.one_lt_card.mpr
    ⟨q,Finset.mem_inter.mpr ⟨v,t⟩,p,Finset.mem_inter.mpr ⟨a,u⟩,e⟩⟩,u⟩

theorem neighbours_two (h : Balanced D) (g : Drawing.Genuine D) (a : p ∈ corners D i) :
    (star D i p).card = 2 := by
  have e : ((corners D i).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem a,three_folded g]
  obtain ⟨q,r,d,w⟩ := Finset.card_eq_two.mp e
  have b : q ∈ (corners D i).erase p := by rw [w];simp
  have c : r ∈ (corners D i).erase p := by rw [w];simp
  obtain ⟨dq,hq⟩ := Finset.mem_erase.mp b
  obtain ⟨dr,hr⟩ := Finset.mem_erase.mp c
  obtain ⟨j,n,u,v,s⟩ := neighbours h dq.symm a hq
  obtain ⟨k,m,t,y,z⟩ := neighbours h dr.symm a hr
  have ne : j ≠ k := by
    intro bad
    subst k
    have f : corners D i ⊆ corners D j := by
      rw [← Finset.insert_erase a,w]
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have eq := Finset.eq_of_subset_of_card_le f (by rw [three_folded g,three_folded g])
    exact n (g.distinct (by rw [initial,initial,eq]))
  refine Finset.card_eq_two.mpr ⟨j,k,ne,?_⟩
  ext l
  rw [star_iff a,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨o,f,x,r₁,r₂⟩
    rw [w,Finset.mem_insert,Finset.mem_singleton] at r₁
    rcases r₁ with rfl|rfl
    · exact .inl (s l o f r₂)
    exact .inr (z l o f r₂)
  rintro (rfl|rfl)
  · exact ⟨n,u,q,b,v⟩
  exact ⟨m,t,r,c,y⟩

theorem surface (h : Balanced D) (g : Drawing.Genuine D)
    (e : 2 * (nodes D).card = Fintype.card α + 4) : Sphere D := by
  refine ⟨fun i _ => neighbours_two h g, fun _ _ _ => equal_joint h, ?_⟩
  simp only [three_folded g,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

#print axioms surface
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
