import SolverPairedCodes
import SolverPairedHingeBoth

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity DividerSpine
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

structure PairCost {Ω : Type} (s : Ω → Word) (f : Ω → ℕ × ℕ) : Prop where
  one : Count s (fun x => (f x).1)
  two : Count s (fun x => (f x).2)

theorem PairCost.change {Ω : Type} {s : Ω → Word} {f g : Ω → ℕ × ℕ}
    (h : PairCost s f) (e : ∀ x, f x = g x) : PairCost s g := (funext e) ▸ h

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)

theorem cut_location (b : Bool) (i : Fin (groups I)) :
    Consecutive (Z.baseSheet S (before b i)).outline (Hinge.sourcePt Z S b i) (Hinge.targetPt Z S b i) ∧
    Consecutive (Z.baseSheet S (some (b,i))).outline (Hinge.targetPt Z S b i) (Hinge.sourcePt Z S b i) := by
  cases b
  · simp only [Hinge.sourcePt,Hinge.targetPt,Bool.false_eq_true,ite_false]
    exact left_seam (Z.rowCuts S) (Z.colCuts S) i
      (Z.baseSheet S (before false i)).outline
      (Z.baseSheet S (some (false,i))).outline
  · simp only [Hinge.sourcePt,Hinge.targetPt,ite_true]
    exact right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i
      (Z.baseSheet S (before true i)).outline
      (Z.baseSheet S (some (true,i))).outline

theorem cut_codes (b : Bool) (i : Fin (groups I)) :
    codes Z S (.inl (some (b,i))) =
      ((Z.baseSheet S (before b i)).outline.ordinal (Z.supportHead S (before b i))
        (cut_location Z S b i).1.choose,
       (Z.baseSheet S (some (b,i))).outline.ordinal (Z.supportHead S (some (b,i)))
        (cut_location Z S b i).2.choose) := by
  have e : Z.link (.inl (before b i)) (.inl (some (b,i))) := ⟨b,i,rfl,rfl⟩
  have g := cut_location Z S b i
  exact codes_read Z S e g.1.choose g.2.choose
    (Hinge.parentCut Z S b i e _ g.1.choose_spec.1 g.1.choose_spec.2)
    (Hinge.childCut Z S b i e _ g.2.choose_spec.1 g.2.choose_spec.2)

#print axioms cut_codes
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
