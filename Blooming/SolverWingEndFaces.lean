import SolverWingAtCell

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (slope)
open Blade (Chain Isometric)

variable {ι : Type} {f : ι → Face} {M : Fans I f} {w : Assembly I S T}
  {b : BoardSize I r (bound I)} {p : Data I} {i : A I} {j : B I}

namespace Fans.Working
variable (d : M.Working w b p)
include d

theorem tail (q : A I ⊕ B I) : ∃ U : Trial f, TerminalTest U (M.cost r q) := by
  have small : paint I r ≤ 3 := (abs_le.mp b.modest).2
  cases q with
  | inl i =>
    have h := rowEnd_good I i small
    have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 i (rowEnd I i).val
    obtain ⟨a,u,_⟩ := d.observe (rowEnd I i).property (h.1 _ v.2).1 (h.2 _ v.1).1
    rw [FanSample.rowLast] at u
    exact a.row_test h (times (leftChain (K:=I) S) (orderL I i).isLt.le).1 u
  | inr j =>
    have h := colEnd_good I j small
    have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 (colEnd I j).val j
    obtain ⟨a,_,u⟩ := d.observe (colEnd I j).property (h.1 _ v.2).1 (h.2 _ v.1).1
    rw [FanSample.colLast] at u
    exact a.col_test h (times (rightChain (K:=I) T) (orderR I j).isLt).1 u

theorem state (safe : Safe f) :
    misses (padded I) (selector I) (marked I) p ∧
      (∀ i, M.cost r i < 10000) ∧
      (∀ j, |w.α j| < 1) ∧ (∀ j, |w.β j| < 1) ∧ w.z < 1 := by
  have wall : ¬ Book.Machine.wall w.α w.β w.z :=
    fun h => (actual I S T).guard_hit w.α w.β w.z w.spine.lower h d.supports safe
  unfold Book.Machine.wall at wall
  push Not at wall
  refine ⟨?_,?_,wall⟩
  · by_contra v
    obtain ⟨t,h⟩ := d.logic v
    exact logic_hit t h safe
  intro i
  apply (d.energy i).lt_of_ne
  intro eq
  obtain ⟨t,h⟩ := d.tail i
  rw [eq] at h
  exact fan_hit t h safe

#print axioms tail
#print axioms state
end Fans.Working
end TriangleTree.Crossing
