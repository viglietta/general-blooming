import SolverShellShiftAddressBook
import SolverShellShiftPanelRange
import SolverShellShiftBranches

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.AddressBook
open Complexity Schedule
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : AddressBook s I) (ord : ∀ x, BlockOrder (I x))
    (i : ∀ x, Fin (groups (I x))) (u : Count s (fun x => (i x).val))
include h u

theorem rowMark : Count s (fun x => (assigned ord x).rowMark (i x)) := by
  let A := fun x => Row (I x)
  let c := Serial.labels A
  have all := h.lift Sigma.fst (Computes.outer s c)
  have e := all.left (fun y => ord y.1) (l:=fun y => y.2) (Computes.inner s c)
  have k : Count s (fun x => (assigned ord x).rowKey ((assigned ord x).rowFirst (i x))) :=
    (Count.mul (Count.const s 4)
      (Count.add (Count.mul (Count.const s 2) u) (Count.const s 1))).change
      fun x => congrArg Bridge.Emit.ones ((assigned ord x).row_key (i x)).symm
  have p := Count.rank (A:=A) (c:=c) (l:=fun x => Serial.list (A x))
    (key:=fun x => (assigned ord x).rowKey) (i:=fun x => (assigned ord x).rowFirst (i x))
    h.rows.words (fun _ => Serial.nodup _) (fun _ => Serial.total) e.priority k
  exact Count.sub p (Count.const s 2)

theorem colMark : Count s (fun x => (assigned ord x).colMark (i x)) := by
  let A := fun x => Col (I x)
  let c := Serial.labels A
  have all := h.lift Sigma.fst (Computes.outer s c)
  have e := all.right (fun y => ord y.1) (k:=fun y => y.2) (Computes.inner s c)
  have k : Count s (fun x => (assigned ord x).colKey ((assigned ord x).colFirst (i x))) :=
    (Count.mul (Count.const s 4)
      (Count.mul (Count.const s 2) (Count.add u (Count.const s 1)))).change
      fun x => congrArg Bridge.Emit.ones ((assigned ord x).col_key (i x)).symm
  have p := Count.rank (A:=A) (c:=c) (l:=fun x => Serial.list (A x))
    (key:=fun x => (assigned ord x).colKey) (i:=fun x => (assigned ord x).colFirst (i x))
    h.cols.words (fun _ => Serial.nodup _) (fun _ => Serial.total) e.priority k
  exact Count.sub p (Count.const s 2)

#print axioms rowMark
#print axioms colMark
end FreeNet.Distributed.Twelve.ShellScale.Code.AddressBook
