import SolverWingEndFaces
import SolverWingStableChecks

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
variable {g : ι → Face} (δ : ∀ j, NearFace (r^47) (f j) (g j))
include d δ

theorem logicNear (z : ¬ misses (padded I) (selector I) (marked I) p) :
    ∃ t : Trial g, LogicTest t := by
  unfold misses at z
  obtain ⟨i,u⟩ := not_forall.mp z
  obtain ⟨j,v⟩ := not_forall.mp u
  have hit : occupied I (plan I) i j := by
    left
    intro eq
    apply v
    intro x y h
    have bad := eq.symm.trans h
    cases bad
  obtain ⟨⟨c,l⟩,⟨e,k⟩⟩ := Profile.penalties (d:=paint I r) v
  obtain ⟨a,_,_⟩ := d.observe hit c e
  exact a.logicalNear δ l k

theorem supportsNear (e : Edge (links I)) :
    ∃ U : Trial g, (actual I S T).Check w.α w.β w.z U e := by
  let i := (plan I).l e
  let j := (plan I).r e
  have h : Comparisons.guard I (plan I) i j := ⟨e,rfl,rfl⟩
  have a := Profile.terminal_site (plan I) (free_plan I)
    (show paint I r ≤ 3 from (abs_le.mp b.modest).2) (Or.inl h)
  have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 i j
  obtain ⟨c,_,_⟩ := d.observe (Or.inr h) (a.1 _ v.2).1 (a.2 _ v.1).1
  exact c.wallNear δ

theorem tailNear (q : A I ⊕ B I) : ∃ U : Trial g, TerminalTest U (M.cost r q) := by
  have small : paint I r ≤ 3 := (abs_le.mp b.modest).2
  cases q with
  | inl i =>
    have h := rowEnd_good I i small
    have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 i (rowEnd I i).val
    obtain ⟨a,u,_⟩ := d.observe (rowEnd I i).property (h.1 _ v.2).1 (h.2 _ v.1).1
    rw [FanSample.rowLast] at u
    exact a.row_testNear δ h (times (leftChain (K:=I) S) (orderL I i).isLt.le).1 u
  | inr j =>
    have h := colEnd_good I j small
    have v := pair_bounds (r:=p) (z:=4) d.signals.1 d.signals.2.1 d.signals.2.2 (colEnd I j).val j
    obtain ⟨a,_,u⟩ := d.observe (colEnd I j).property (h.1 _ v.2).1 (h.2 _ v.1).1
    rw [FanSample.colLast] at u
    exact a.col_testNear δ h (times (rightChain (K:=I) T) (orderR I j).isLt).1 u

#print axioms logicNear
#print axioms supportsNear
#print axioms tailNear
end Fans.Working
end TriangleTree.Crossing
