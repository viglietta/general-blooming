import SolverWingSparse
import SolverWingMachine

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
noncomputable section

variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Design := Guards (Pattern.Edge (links I)) (A I) (B I)
def guard (G : Design I) (i : A I) (j : B I) := ∃ e, G.l e = i ∧ G.r e = j
def occupied (G : Design I) (i : A I) (j : B I) := ¬vacant I i j ∨ guard I G i j

def row (G : Design I) (i : A I) := univ.filter (occupied I G i)
def column (G : Design I) (j : B I) := univ.filter fun i => occupied I G i j

theorem eight {G : Design I} (h : thin G) (i : A I) : (row I G i).card ≤ 8 := by
  obtain ⟨t,sz,e⟩ := h.1 i
  let s := used (padded I) (selector I) (marked I) i
  have c : s.card ≤ 5 := used_card _ _ _
    (GuardPadding.occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I)) _
  refine (card_le_card (show row I G i ⊆ s ∪ t from ?_)).trans
    ((card_union_le s t).trans (Nat.add_le_add c sz))
  intro j hj
  rcases (mem_filter.mp hj).2 with a|⟨p,l,r⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases eq : rect (padded I) (selector I) (marked I) i j
    · exact (a eq).elim
    · rfl
  · exact mem_union_right _ (r ▸ e p l)

theorem seven {G : Design I} (h : thin G) (j : B I) : (column I G j).card ≤ 7 := by
  obtain ⟨t,sz,e⟩ := h.2 j
  let s := GuardSlots.rightUsed (padded I) (selector I) (marked I) j
  have c : s.card ≤ 5 := GuardSlots.rightUsed_card _ _ _
    (GuardPadding.unary (ForkTransfer.G I) _ _ (ForkTransfer.unary I)) _
  refine (card_le_card (show column I G j ⊆ s ∪ t from ?_)).trans
    ((card_union_le s t).trans (Nat.add_le_add c sz))
  intro i hi
  rcases (mem_filter.mp hi).2 with a|⟨p,l,r⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases eq : rect (padded I) (selector I) (marked I) i j
    · exact (a eq).elim
    · rfl
  · exact mem_union_right _ (l ▸ e p r)

theorem design : ∃ G : Design I, (∀ i j, guard I G i j → vacant I i j) ∧
    (∀ i, (row I G i).card ≤ 8) ∧ (∀ j, (column I G j).card ≤ 7) ∧
    G.margin = (Fintype.card (Pattern.Edge (links I)) : ℝ)⁻¹ / (4 * ((4*links I+2 : ℕ) : ℝ)) := by
  obtain ⟨G,d,r,h,v,_⟩ := sparse I
  refine ⟨G,?_,eight I h,seven I h,?_⟩
  · rintro _ _ ⟨e,rfl,rfl⟩
    exact v e
  · rw [Guards.margin,r,d]

#print axioms design
end
end TriangleTree.Comparisons
