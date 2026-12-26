import SolverTriangularSerialWingDesign
import SolverWingEnds

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

variable {k : ℕ} (K : SingleCut.Instance k)

abbrev rowPlace (i : A K) := {j : B K // occupied K (plan K) i j}
abbrev colPlace (j : B K) := {i : A K // occupied K (plan K) i j}

theorem rowPlace_count (i : A K) : 0 < Fintype.card (rowPlace K i) ∧
    Fintype.card (rowPlace K i) ≤ 8 := by
  obtain ⟨j,a,_⟩ := endL (plan K) i
  exact ⟨Fintype.card_pos_iff.mpr ⟨⟨j,a⟩⟩,by
    simp only [rowPlace,Fintype.card_subtype]
    exact eight K (plan_thin K) i⟩

theorem colPlace_count (j : B K) : 0 < Fintype.card (colPlace K j) ∧
    Fintype.card (colPlace K j) ≤ 7 := by
  obtain ⟨i,a,_⟩ := endR (plan K) j
  exact ⟨Fintype.card_pos_iff.mpr ⟨⟨i,a⟩⟩,by
    simp only [colPlace,Fintype.card_subtype]
    exact seven K (plan_thin K) j⟩

#print axioms rowPlace_count
#print axioms colPlace_count

end TriangleTree.Comparisons.Wing
