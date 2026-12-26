import SolverWingParcel
import SolverShellShiftFlags
import SolverShellShiftHalf

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word}

variable {n : X → ℕ} {i : ∀ x, Fin (n x)}
    (h : Count s n) (k : Count s (fun x => (i x).val))

include h k

theorem group_read : Count s (fun x => group (i x)) := by
  let u := fun x => (i x).val / 26
  let v := fun x => n x / 26 - 1
  have a : Count s u := Count.quotient 26 (by decide) k
  have b : Count s v := (Count.quotient 26 (by decide) h).sub (Count.const s 1)
  apply (Count.branch (Count.lt a b) a b).change
  intro x
  exact congrArg Bridge.Emit.ones
    (show (if u x < v x then u x else v x) = min (u x) (v x) by split <;> omega)

theorem offset_read : Count s (fun x => offset (i x)) :=
  (Count.const _ 26).mul (group_read (i:=i) h k)

theorem length_read : Count s (fun x => length (i x)) :=
  Count.branch (Count.eq ((group_read (i:=i) h k).add (Count.const s 1))
    (Count.quotient 26 (by decide) h)) (h.sub (offset_read (i:=i) h k)) (Count.const s 26)

#print axioms length_read
end
end TriangleTree.Comparisons.Local
