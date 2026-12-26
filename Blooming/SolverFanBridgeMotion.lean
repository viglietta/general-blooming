import SolverFanBridgeUniform
import SolverSmallRemoteFree

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Book.Jacket.Grid (manufactured)

theorem enough_room {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) : RoomFor s I := by
  have A := Grid.production h ord
  exact SweepTest.free_scale h ord (fun x => manufactured (I x))
    A.radius A.color A.inventory A.swing A.phase.cos A.sealed A.fine A.low

theorem uniform_from_order (ord : ∀ i : NCLWord.Input, Serial.Policy i.2) : Uniform :=
  give_uniform ord (enough_room (I:=fun i : NCLWord.Input => i.2)
    (Computes.source request) ord)

#print axioms enough_room
#print axioms uniform_from_order
end TriangleTree.SmallTest
