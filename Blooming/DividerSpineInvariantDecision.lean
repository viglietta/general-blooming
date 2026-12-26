import DividerSpineInvariantModel

noncomputable section
namespace FreeNet.Distributed.Twelve.Decision
open Bridge Complexity

def staticTarget (rule : Drawing.Rule) (i : NCLWord.Input) : Prop :=
  (Model.chosen i.2).staticInput.data.Blooms rule

def fixedLanguage (rule : Drawing.Rule) := Source.Wire.recorded (staticTarget rule)

theorem fixed_eq (rule : Drawing.Rule) : fixedLanguage rule = language rule := by
  have e : staticTarget rule = possible rule := by
    funext i
    exact propext ((Model.static_exact i.2 rule).trans (meaning rule i).symm)
  rw [fixedLanguage,language,e]

theorem fixed_table (rule : Drawing.Rule) {n : ℕ} (I : SingleCut.Instance n) :
    fixedLanguage rule (Source.Wire.wiring I) ↔ (Model.chosen I).staticInput.data.Blooms rule := by
  rw [fixed_eq,table,Model.static_exact]

theorem fixed_complete (rule : Drawing.Rule) :
    TapeSpace.InPSPACE (fixedLanguage rule) ∧
    (∀ A, TapeSpace.InPSPACE A → PolyRed A (fixedLanguage rule)) := by
  rw [fixed_eq]
  exact complete rule

#print axioms fixed_eq
#print axioms fixed_table
#print axioms fixed_complete
end FreeNet.Distributed.Twelve.Decision
