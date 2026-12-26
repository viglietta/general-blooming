import SolverWingLast
import SolverWingWeights

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {I : SingleCut.Instance k} (G : Design I)
set_option synthInstance.maxSize 512

theorem endL (i : A I) :
    ∃ j, occupied I G i j ∧ (guard I G i j ∨ broad i j) ∧
      ∀ y, occupied I G i y → orderR I y ≤ orderR I j := by
  obtain ⟨e,r⟩ := Balance.left_onto G i R.g
  have non : (row I G i).Nonempty :=
    ⟨G.r e,mem_filter.mpr ⟨mem_univ _,.inr ⟨e,r,rfl⟩⟩⟩
  obtain ⟨j,h,b⟩ := exists_max_image _ (orderR I) non
  have live := (mem_filter.mp h).2
  have last : ∀ y, occupied I G i y → orderR I y ≤ orderR I j :=
    fun y p => b y (mem_filter.mpr ⟨mem_univ _,p⟩)
  exact ⟨j,live,last_row live last,last⟩

theorem endR (j : B I) :
    ∃ i, occupied I G i j ∧ (guard I G i j ∨ broad i j) ∧
      ∀ x, occupied I G x j → orderL I x ≤ orderL I i := by
  obtain ⟨e,r⟩ := Balance.right_onto G L.v j
  have non : (column I G j).Nonempty :=
    ⟨G.l e,mem_filter.mpr ⟨mem_univ _,.inr ⟨e,rfl,r⟩⟩⟩
  obtain ⟨i,h,b⟩ := exists_max_image _ (orderL I) non
  have live := (mem_filter.mp h).2
  have last : ∀ x, occupied I G x j → orderL I x ≤ orderL I i :=
    fun x p => b x (mem_filter.mpr ⟨mem_univ _,p⟩)
  exact ⟨i,live,last_col live last,last⟩

#print axioms endL
#print axioms endR
end
end TriangleTree.Comparisons
