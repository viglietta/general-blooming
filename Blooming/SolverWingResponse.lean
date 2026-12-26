import SolverWingLaminar
import AcyclicBook

namespace TriangleTree.Balance.Splits
open SaddleMount.AcyclicStress Finset
noncomputable section
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  {A : Stations X} (F : Splits X J A)

theorem lever (j k : J) :
    (A.probe (F.low j)).read (A.axis (F.span k)) -
      (A.probe (F.high j)).read (A.axis (F.span k)) =
        if k ∈ F.above j then A.mean (F.hi j) - A.mean (F.lo j) else 0 := by
  split
  · rename_i h
    have sub := F.mem.mp h
    rw [A.inside (F.low j) ((F.left j).trans sub),
      A.inside (F.high j) ((F.right j).trans sub)]
    ring
  · rename_i h
    rcases F.nested j k with sub|sub|sub|dis
    · exact (h (F.mem.mpr sub)).elim
    · rw [A.contains (F.low j) (F.occupied k) sub,
        A.outside (F.high j) ((F.disjoint j).symm.mono_right sub),sub_zero]
    · rw [A.contains (F.high j) (F.occupied k) sub,
        A.outside (F.low j) ((F.disjoint j).mono_right sub),sub_zero]
    · rw [A.outside (F.low j) (dis.mono_left (F.left j)),
        A.outside (F.high j) (dis.mono_left (F.right j)),sub_zero]

def wing : Wing X J where
  axis j := A.axis (F.span j)
  a j := A.probe (F.low j)
  b j := A.probe (F.high j)
  gap j := A.mean (F.hi j) - A.mean (F.lo j)
  lower j := A.gap _ _ (F.low j) (F.high j) (F.order j)
  above := F.above
  step := F.step
  lever := F.lever

theorem mean_zero (j : J) : ∑ i, A.w i * F.wing.axis j i = 0 :=
  A.balance (F.occupied j)

#print axioms wing
#print axioms mean_zero
end
end TriangleTree.Balance.Splits
