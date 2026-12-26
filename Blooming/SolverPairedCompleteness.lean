import SolverPairedReduction
import SolverRelayMembership

namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge.TapeSpace SaddleShell FiniteDrawing

def Complete (A : Language) : Prop :=
  InPSPACE A ∧ ∀ L, InPSPACE L → PolyRed L A

theorem Build.complete (H : Build) (r : ContactPolicy) (s : Bool) :
    Complete (Occurrence.Affine.onWord r s) :=
  ⟨Compile.drawing_membership r s,H.hard r s⟩

theorem Build.occurrence (H : Build) (r : ContactPolicy) (s : Bool) :
    Complete (Occurrence.onWord r s) := by
  have e : Occurrence.Affine.onWord r s = Occurrence.onWord r s :=
    funext fun w => propext (Occurrence.Affine.onWord_eq r s w)
  rw [← e]
  exact H.complete r s

theorem Build.binary (H : Build) (r : ContactPolicy) :
    Complete (Binary.language r) := by
  have e : Occurrence.Affine.onWord r false = Binary.language r :=
    funext fun w => propext (Occurrence.Affine.ordinary_iff r w)
  rw [← e]
  exact H.complete r false

theorem Build.three (H : Build) :
    Complete (Binary.language .openFaces) ∧
    Complete (Binary.language .original) ∧
    Complete (Occurrence.Affine.onWord .original true) :=
  ⟨H.binary _,H.binary _,H.complete _ _⟩

#print axioms Build.complete
#print axioms Build.three
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
