import SolverWingTerminal
import SolverShellShiftMiddle
import SolverShellShiftPicks

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {I : SingleCut.Instance k}

variable {Y : Type} [Fintype Y] [SerialTag Y]
set_option synthInstance.maxSize 512

def tierCode (p : Y → Prop) (x : Y) := if p x then (SerialTag.rank x).val
  else Fintype.card Y + (SerialTag.rank x).val

@[instance_reducible] def tags (p : Y → Prop) : SerialTag Y where
  tag := tierCode p
  inj := by
    intro x y h
    apply SerialTag.rank_inj
    apply Fin.ext
    have i := (SerialTag.rank x).isLt
    have j := (SerialTag.rank y).isLt
    unfold tierCode at h
    split_ifs at h <;> omega

def tier (p : Y → Prop) : Y ≃ Fin (Fintype.card Y) :=
  @SerialTag.order Y _ (tags p)

theorem first {p : Y → Prop} {x y : Y} (a : p x) (b : ¬p y) :
    tier p x < tier p y := by
  have e : tierCode p x < tierCode p y := by
    rw [tierCode,tierCode,ite_eq_left a,ite_eq_right b]
    exact (SerialTag.rank x).isLt.trans_le (Nat.le_add_right _ _)
  let _ := tags p
  exact SerialTag.lower_lt (a:=x) (b:=y) e

def orderL (I : SingleCut.Instance k) := tier (earlyL (I:=I))
def orderR (I : SingleCut.Instance k) := tier (fun j => ¬lateR (I:=I) j)

#print axioms first
end
end TriangleTree.Comparisons
