import SolverFanBallExchange

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Exchange
open Square (arc)

def surface : Set Point :=
  {p | p ∈ box3 ∧ (p.2.1 = 1 ∨ p.2.2 = 0 ∨ p.2.2 = 1)}

private theorem along {p : Point} (h : p ∈ box3)
    (k : p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 = 0) :
    ∃ u ∈ UnitRange, arc (3*u) p.2.2 = p := by
  rcases p with ⟨x,y,z⟩
  change x = 0 ∨ x = 1 ∨ y = 0 at k
  change x ∈ UnitRange ∧ y ∈ UnitRange ∧ z ∈ UnitRange at h
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := h
  rcases k with rfl|rfl|rfl
  · refine ⟨(2+y)/3,⟨by linarith,by linarith⟩,?_⟩
    unfold arc
    split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  · refine ⟨(1-y)/3,⟨by linarith,by linarith⟩,?_⟩
    unfold arc
    split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  refine ⟨(2-x)/3,⟨by linarith,by linarith⟩,?_⟩
  unfold arc
  split_ifs <;> simp only [Prod.mk.injEq] <;> grind

theorem arc_outer {x z : ℝ} (a : x ∈ UnitRange) (b : z ∈ UnitRange) :
    arc (3*x) z ∈ Fold.outer := by
  obtain ⟨l,h⟩ := a
  obtain ⟨c,d⟩ := b
  unfold arc
  split_ifs <;> simp only [Fold.outer,mem_ofPred_eq,box3,Set.mem_prod,Set.mem_Icc]
    <;> grind

theorem image : map '' Fold.outer = surface := by
  ext p
  constructor
  · rintro ⟨q,⟨h,e⟩,rfl⟩
    refine ⟨in_box h,?_⟩
    rw [depth h]
    rcases e with a|a|a|a
    · obtain ⟨x,u,k⟩ := along h (.inl a)
      exact .inl (by rw [← k,lower u h.2.2])
    · obtain ⟨x,u,k⟩ := along h (.inr (.inl a))
      exact .inl (by rw [← k,lower u h.2.2])
    · obtain ⟨x,u,k⟩ := along h (.inr (.inr a))
      exact .inl (by rw [← k,lower u h.2.2])
    exact .inr a
  rintro ⟨h,e|e⟩
  · exact ⟨_,arc_outer h.1 h.2.2,(lower h.1 h.2.2).trans (by rw [← e])⟩
  obtain ⟨q,k,rfl⟩ := onto.symm.subset h
  rw [depth k] at e
  exact ⟨q,⟨k,.inr (.inr (.inr e))⟩,rfl⟩

#print axioms image
end Exchange
end TriangleTree.Book.Jacket
