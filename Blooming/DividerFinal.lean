import DividerStable
import DividerSpineInvariantDecision

noncomputable section
namespace ContinuousBlooming.Bounded
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Complexity Bridge SaddleShell SaddleShell.DividerMotion
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

def Unshared {n : ℕ} {I : SingleCut.Instance n} (B : Model I) : Prop :=
  ∀ d e, B.X.layout.Adj d e →
    ∃ x y, x ≠ y ∧ B.X.patch d ∩ B.X.patch e = DividerTree.Slabs.Actual.edge2 x y ∧
    ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ f, (1-u) • x + u • y ∈ B.X.patch f ↔ f = d ∨ f = e

theorem unshared {n : ℕ} {I : SingleCut.Instance n} (B : Model I) : Unshared B :=
  fun _ _ => B.X.strict_open B.g.physical (B.g.safe B.folded) (B.g.safe B.flat)

theorem theorem_one :
    ∃ i : NCLWord.Input, let B := Model.chosen i.2
      B.Shape ∧ Unshared B ∧
      (∀ d, (vertices (B.X.polygon d)).ncard ≤ 12) ∧
      Nonempty (B.data.Attempt first last) ∧
      (∀ M : B.data.Attempt first last, M.collision) ∧
      ∀ rule, ¬ B.data.Blooms rule := by
  obtain ⟨i,_,t,_,c,f⟩ := Decision.both false
  let B := Model.chosen i.2
  exact ⟨i,B.shape,unshared B,B.geometry.twelve,t,c rfl,
    fun r h => Bool.false_ne_true ((f r).mp h)⟩

theorem theorem_two (rule : Drawing.Rule) :
    TapeSpace.InPSPACE (Decision.fixedLanguage rule) ∧
    (∀ A, TapeSpace.InPSPACE A → PolyRed A (Decision.fixedLanguage rule)) ∧
    ∀ i : NCLWord.Input, let B := Model.chosen i.2
      B.Shape ∧ Unshared B ∧
      (∀ d, (vertices (B.X.polygon d)).ncard ≤ 12) ∧
      B.X.snapshot = B.staticInput ∧
      (Decision.fixedLanguage rule (Source.Wire.wiring i.2) ↔ B.data.Blooms rule) := by
  obtain ⟨a,b⟩ := Decision.fixed_complete rule
  refine ⟨a,b,fun i => ?_⟩
  let B := Model.chosen i.2
  exact ⟨B.shape,unshared B,B.geometry.twelve,B.canonical,
    (Decision.fixed_table rule i.2).trans (B.canonical_iff rule).symm⟩

theorem common_reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => Source.Wire.wiring (i w).2) ∧
      ∀ w, let B := Model.chosen (i w).2
        B.Shape ∧ Unshared B ∧
        Fintype.card B.X.layout.Face ≤ 700 * (Source.Wire.wiring (i w).2).length + 30030 ∧
        Nonempty (B.data.Attempt first last) ∧
        (A w → B.X.ExactBloom) ∧
        (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
        ∀ rule, (A w ↔ Decision.fixedLanguage rule (Source.Wire.wiring (i w).2)) ∧
          (A w ↔ B.staticInput.data.Blooms rule) := by
  obtain ⟨i,p,H⟩ := Decision.common A h
  refine ⟨i,p,fun w => ?_⟩
  let B := Model.chosen (i w).2
  obtain ⟨_,c,t,yes,no,hf⟩ := H w
  refine ⟨B.shape,unshared B,c,t,yes,no,fun r => ?_⟩
  rw [Decision.fixed_eq]
  exact ⟨(hf r).1,(hf r).2.trans (B.canonical_iff r)⟩

#print axioms theorem_one
#print axioms theorem_two
#print axioms common_reduction
end ContinuousBlooming.Bounded
