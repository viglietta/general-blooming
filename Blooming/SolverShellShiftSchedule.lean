import SolverShellShiftEndpointTags

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Schedule
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {n : ℕ} (I : SingleCut.Instance n)

theorem ranking : BlockOrder I := ⟨fun _ => rfl,fun _ => rfl⟩

theorem ordered : Ordered (Bits I) (Rows I) := (ranking I).sorted

def build : Scheme I := fixed I (ordered I)

theorem full_cross (i j) :
    entry I ((build I).P.left i) ((build I).P.right j) = none :=
  cross_blank I (ordered I) i j

#print axioms build
#print axioms full_cross
end FreeNet.Distributed.Twelve.ShellScale.Schedule
