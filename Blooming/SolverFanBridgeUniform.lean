import SolverFanBridgeScale
import SolverFanBridgeReduction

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

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)}

def RoomFor (s : X → Word) {n : X → ℕ} (I : ∀ x, SingleCut.Instance (n x)) :=
  ∃ w, Scalar s w ∧ ∀ x, 0 < w x ∧ ∀ μ, 0 < μ → μ ≤ w x → (manufactured (I x)).Free μ

theorem given_room (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) (w : RoomFor s I) : Writable s I := by
  obtain ⟨u,a,r⟩ := w
  exact Grid.provisioned h ord a r

def request (i : NCLWord.Input) := NCLWord.encode i.2

theorem give_uniform
    (ord : ∀ i : NCLWord.Input, Serial.Policy i.2)
    (w : RoomFor request (n:=fun i => i.1) (fun i => i.2)) : Uniform :=
  given_room (I:=fun i : NCLWord.Input => i.2) (Computes.source request) ord w

#print axioms give_uniform
end TriangleTree.SmallTest
