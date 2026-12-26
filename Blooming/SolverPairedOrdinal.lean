import SolverShellShiftOrdinal
import SolverPairedRaw

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open DividerSpine (Sheet)

theorem raw_number (A : Sheet) (v i : A.outline.Vertex) :
    raw A v (A.number i) = A.outline.ordinal v i := by
  let e := Equiv.ofBijective A.number (edge_tag A)
  change ((A.outline.labels v).symm (e.symm (e i))).val =
    ((A.outline.labels v).symm i).val
  rw [Equiv.symm_apply_apply]

#print axioms raw_number
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
