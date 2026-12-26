import SolverWingWeights

namespace TriangleTree.Balance
open SaddleMount.AcyclicStress Finset
noncomputable section

variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R] [Fintype J] [Fintype K]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K]
  (G : Guards E L R) {x : L → ℝ} {y : R → ℝ}
  (F : Splits L J (left G x)) (H : Splits R K (right G y))

def machine : Book.Machine E L R J K where
  G := G
  A := F.wing
  B := H.wing
  leftMean j := (aggregate G.p G.l (F.wing.axis j)).trans (F.mean_zero j)
  rightMean j := (aggregate G.p G.r (H.wing.axis j)).trans (H.mean_zero j)

theorem simultaneous (α : J → ℝ) (β : K → ℝ) (z : ℝ)
    (hz : 0 ≤ z) (wall : Book.Machine.wall α β z) :
    ∃ e, lift F.wing.axis α (G.l e) + lift H.wing.axis β (G.r e) - z <
      -min G.margin (1 / 4) :=
  (machine G F H).compression α β z hz wall

#print axioms machine
#print axioms simultaneous
end
end TriangleTree.Balance
