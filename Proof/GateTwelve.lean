import GateBoundLinks
import GateProblem
import IntegerTwelveAnswer
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open ContinuousBlooming.Drawings.Integer (File embed code language)
open ContinuousBlooming.Drawings.Integer.Triangles (solid)

open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open ContinuousBlooming.Drawings.Integer (check check_spec membership)
open ContinuousBlooming.Drawings.Integer.Triangles (read_code)
open TriangleTree.SmallTest (request)


open ContinuousBlooming.Drawings.Integer.Gate (Legal)

theorem validated_machine (L : Language) (h : TapeSpace.InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ Output i.2 f ∧ Legal .bounded f ∧ (L w ↔ i.2.canReverse) ∧
      ∀ r b, L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  obtain ⟨j,l,u,T⟩ := supplied
  have H : Start request (fun i : NCLWord.Input => i.2) := Computes.source _
  obtain ⟨v,p,e⟩ := Table.mesh_cost H u T
  obtain ⟨i,q,d⟩ := TwoRows.signed_hard L h
  refine ⟨fun w => v (request (i w)),polyTime_comp (g:=v) p q,fun w => ?_⟩
  have r := (T (i w)).result
  have g := (T (i w)).valid
  refine ⟨i w,_,e (i w),r,g.legal g.bounded_links,d w,fun a b => ?_⟩
  exact ((d w).trans (r.answer a b).symm).trans (read_code _ a b)

#print axioms validated_machine
end PairedInteger.Strip.Topology
end
