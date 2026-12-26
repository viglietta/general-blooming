import SolverWingAssembly
import SolverSampleUniform
import SolverBookDyadic

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Canonical

variable {k n : ℕ} (I : SingleCut.Instance k) {r s : ℝ}

theorem shrink (v : Space s n) (p : 0 < r) (l : r ≤ s) : Space r n :=
  ⟨⟨p,l.trans v.tiny⟩,v.room.trans (one_div_le_one_div_of_le
    (by positivity) (mul_le_mul_of_nonneg_left l (by norm_num))),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 40)
      (by norm_num)) v.tight⟩

def parameter (I : SingleCut.Instance k) :=
  min (Book.Attach.radius I) (error (quota I) /
    coefficient (FanSample.bound I) (Fintype.card (A I)) (Fintype.card (B I)))

theorem room : 32 ≤ FanSample.bound I := le_trans (by norm_num) (FanSample.large ..)
theorem slack : 0 < quota I := lt_min (plan I).margin_pos (by norm_num)

theorem pos : 0 < parameter I := by
  have z := charge (room I)
  have y := slack I
  have k : 0 < TriangleTree.Scale.accuracy (FanSample.bound I) := lt_of_lt_of_le one_pos z
  apply lt_min (spaceL I).pos
  unfold error coefficient price
  positivity

theorem left : Space (parameter I) (Fintype.card (A I)) :=
  shrink (spaceL I) (pos I) (min_le_left _ _)

theorem right : Space (parameter I) (Fintype.card (B I)) :=
  shrink (spaceR I) (pos I) (min_le_left _ _)

theorem board : BoardSize I (parameter I) (FanSample.bound I) :=
  tune (room I) (slack I) (min_le_right _ _) (left I).toSmall (min_le_right _ _)

#print axioms board
#print axioms left
#print axioms right
end Canonical
end TriangleTree.Crossing
