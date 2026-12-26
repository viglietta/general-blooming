import SolverFanBridgeReindex
import SolverFanBridgeHinges
import SolverRelayMembership
import SolverTriangularSerialPolicy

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

def ValidFile (w : Word) :=
  ∃ p, Physical.Drawing.decodeFile w = some p ∧ Output.triangular p ∧
    Drawing.Genuine (Paired.contents (decodeRows p))

theorem Presentation.valid {n : ℕ} {I : SingleCut.Instance n} {w : Word}
    (p : Presentation I w) : ValidFile w := by
  obtain ⟨k,r,t,f,g,v,⟨e⟩⟩ := p
  exact ⟨k,r,t,Drawing.reindex e (Drawing.intrinsic v)⟩

def Uniform :=
  Writable (fun i : NCLWord.Input => NCLWord.encode i.2) (n:=fun i => i.1) (fun i => i.2)

theorem Uniform.coordinate_reduction (q : Uniform) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ValidFile (u w) ∧
      ∀ d : ContactPolicy, ∀ y : Bool, A w ↔ Occurrence.Affine.onWord d y (u w) := by
  let s := fun i : NCLWord.Input => NCLWord.encode i.2
  obtain ⟨u,t,k⟩ := Writable.machine q
  obtain ⟨i,p,ok⟩ := TwoRows.signed_hard A h
  exact ⟨fun w => u (s (i w)),polyTime_comp (g:=u) t p,fun w =>
    ⟨(k (i w)).1.valid,fun d y => (ok w).trans ((k (i w)).2 d y).symm⟩⟩

theorem Uniform.complete (q : Uniform) (d : ContactPolicy) (b : Bool) :
    TapeSpace.InPSPACE (Occurrence.Affine.onWord d b) ∧
      ∀ A, TapeSpace.InPSPACE A → ∃ u : Word → Word, PolyTime u ∧
        ∀ w, ValidFile (u w) ∧ (A w ↔ Occurrence.Affine.onWord d b (u w)) := by
  refine ⟨Compile.drawing_membership d b,?_⟩
  intro A h
  obtain ⟨u,v,k⟩ := q.coordinate_reduction A h
  exact ⟨u,v,fun w => ⟨(k w).1,(k w).2 d b⟩⟩

#print axioms Uniform.coordinate_reduction
#print axioms Uniform.complete
end TriangleTree.SmallTest
