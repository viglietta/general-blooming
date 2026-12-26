import SolverPairedCut
import SolverShellShiftHingeCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge DividerSpine
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (a : Scalar s r)
include h a

theorem cut_cost (b : Bool) (i : ∀ x, Fin (groups (I x))) (u : Count s (fun x => (i x).val)) :
    PairCost s (fun x => codes (schedule ord x) (S x) (.inl (some (b,i x)))) := by
  have c := fun x => cut_location (schedule ord x) (S x) b (i x)
  have t (x) := cut_codes (schedule ord x) (S x) b (i x)
  refine PairCost.change (f:=fun x =>
    ((((schedule ord x).baseSheet (S x) (before b (i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (before b (i x))) (c x).1.choose),
     (((schedule ord x).baseSheet (S x) (some (b,i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (some (b,i x))) (c x).2.choose))) ?_ (fun x => (t x).symm)
  cases b
  · exact ⟨countParentL h ord S a i u (fun x => (c x).1.choose)
      (fun x => by simpa only [Hinge.sourcePt,Bool.false_eq_true,ite_false] using (c x).1.choose_spec.1),
      countChildL h ord S a i u (fun x => (c x).2.choose)
      (fun x => by simpa only [Hinge.targetPt,Bool.false_eq_true,ite_false] using (c x).2.choose_spec.1)⟩
  · exact ⟨countParentR h ord S a i u (fun x => (c x).1.choose)
      (fun x => by simpa only [Hinge.sourcePt,ite_true] using (c x).1.choose_spec.1),
      countChildR (s:=s) ord S i (fun x => (c x).2.choose)
      (fun x => by simpa only [Hinge.targetPt,ite_true] using (c x).2.choose_spec.1)⟩

#print axioms cut_cost
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
