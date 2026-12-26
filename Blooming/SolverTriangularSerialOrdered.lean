import SolverTriangularSerialPolicy

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

theorem ordered {n : ℕ} (I : SingleCut.Instance n) : Policy I := by
  constructor
  · intro j i h
    simp only [ForkRelay.slot]
    split <;> rfl
  · intro p
    rfl

#print axioms ordered
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
