import SolverPairedMountL
import SolverPairedMountR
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

theorem mountL_cost (k : ∀ x, Row (I x)) (u : Computes s (fun x => Serial.code (k x))) :
    PairCost s (fun x => codes (schedule ord x) (S x) (.inr (.inl (k x)))) := by
  let c := fun x => mountL_location (schedule ord x) (S x) (k x)
  have t := countMountL h ord S a k u (fun x => (c x).choose) (fun x => (c x).choose_spec.1)
  simp only [mountL_codes]
  exact ⟨t,Count.const s 0⟩

theorem mountR_cost (k : ∀ x, Col (I x)) (u : Computes s (fun x => Serial.code (k x))) :
    PairCost s (fun x => codes (schedule ord x) (S x) (.inr (.inr (k x)))) := by
  let c := fun x => mountR_location (schedule ord x) (S x) (k x)
  have t := countMountR h ord S a k u (fun x => (c x).choose) (fun x => (c x).choose_spec.1)
  simp only [mountR_codes]
  exact ⟨t,Count.const s 0⟩

#print axioms mountL_cost
#print axioms mountR_cost
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
