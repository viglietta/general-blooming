import SolverTriangularSerialWingRank
import SolverTriangularSerialCells
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

section
variable {k : ℕ} (K : SingleCut.Instance k)

theorem enough : 18 ≤ links K + 1 := by unfold links; omega

def init : Small (links K) ≃ A K :=
  (finCongr (counts K).1.symm).trans (orderL K).symm

def target : Large (links K) ≃ B K :=
  finSumFinEquiv.trans ((finCongr (counts K).2.symm).trans (orderR K).symm)

def conflict (i j : Small (links K)) : Prop :=
  ∃ e, src (enough K) e = i ∧ ¬vacant K (init K j) (target K (dst e))

theorem init_order (i : Small (links K)) : (orderL K (init K i)).val = i.val := by
  rw [init,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem target_order (j : Large (links K)) :
    (orderR K (target K j)).val = (finSumFinEquiv j).val := by
  rw [target,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

end

theorem links_read (h : Computes s (fun x => NCLWord.encode (I x))) :
    Count s (fun x => links (I x)) :=
  Count.add (Count.mul (Count.const s 5) (Count.mul (Count.const s 4)
    (Serial.boardSize h))) (Count.const s 46)

theorem early_read {i : ∀ x, A (I x)} (a : Computes s (fun x => code (i x))) :
    Flag s (fun x => earlyL (i x)) := by
  suffices u : Reads s (fun x => earlyL (i x)) from u (fun p => [decide p])
  apply Serial.leftCases (I:=I) (i:=i) a (fun x => earlyL (I:=I x))
  · intro _ _ _ _ _ _
    exact Reads.const _ True
  · intro _ _ _ _ _ _
    exact Reads.const _ False
  · intro j
    fin_cases j <;> exact Reads.const _ False

theorem late_read {i : ∀ x, B (I x)} (a : Computes s (fun x => code (i x))) :
    Flag s (fun x => lateR (i x)) := by
  suffices u : Reads s (fun x => lateR (i x)) from u (fun p => [decide p])
  apply Serial.rightCases (I:=I) (i:=i) a (fun x => lateR (I:=I x))
  · intro _ _ _ _ _ _
    exact Reads.const _ False
  · intro _ _ _ _ _ _
    exact Reads.const _ True
  · intro j
    fin_cases j <;> exact Reads.const _ False

#print axioms conflict
#print axioms links_read
#print axioms early_read
#print axioms late_read

end TriangleTree.Comparisons.Wing
