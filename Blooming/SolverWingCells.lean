import SolverWingGuards
import DividerTwelve

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress
open scoped Classical
noncomputable section

theorem spare {X : Type} [Fintype X] (room : 11 ≤ Fintype.card X)
    (s t : Finset X) (a : s.card ≤ 5) (b : t.card ≤ 5) :
    ∃ j, j ∉ s ∧ j ∉ t := by
  have u := Finset.card_union_le s t
  obtain ⟨j,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (s ∪ t).card < (Finset.univ : Finset X).card by rw [Finset.card_univ]; omega)
  exact ⟨j,fun h => out (Finset.mem_union_left _ h),fun h => out (Finset.mem_union_right _ h)⟩

variable {n : ℕ} (I : SingleCut.Instance n)

abbrev A := L (X (Bits I) (Rows I))
abbrev B := R (Y (Bits I) (Rows I))
def vacant (i : A I) (j : B I) := rect (padded I) (selector I) (marked I) i j = none

theorem shared : Common (vacant I) := by
  obtain ⟨a,b⟩ := counts I
  have left := used_card (padded I) (selector I) (marked I)
    (GuardPadding.occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I))
  have right := GuardSlots.rightUsed_card (padded I) (selector I) (marked I)
    (GuardPadding.unary (ForkTransfer.G I) _ _ (ForkTransfer.unary I))
  constructor
  · intro i k
    obtain ⟨j,h,t⟩ := spare (X:=B I) (by unfold B; omega) _ _ (left i) (left k)
    exact ⟨j,by simpa [used,vacant] using h,by simpa [used,vacant] using t⟩
  · intro j k
    obtain ⟨i,h,t⟩ := spare (X:=A I) (by unfold A; omega) _ _ (right j) (right k)
    exact ⟨i,by simpa [GuardSlots.rightUsed,vacant] using h,
      by simpa [GuardSlots.rightUsed,vacant] using t⟩

def cells : Guards (Pair (vacant I)) (A I) (B I) :=
  letI : Nonempty (A I) := ⟨.v⟩
  uniform (vacant I) (shared I)

theorem free (e : Pair (vacant I)) :
    rect (padded I) (selector I) (marked I) ((cells I).l e) ((cells I).r e) = none :=
  e.property

#print axioms cells
#print axioms free
end
end TriangleTree.Comparisons
