import SolverPairedCutCost
import SolverPairedMountCost
import SolverPairedPairCost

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

theorem support_codes {p : ∀ x, DividerTree.Support (groups (I x))}
    (w : Computes s (fun x => Serial.code (p x))) :
    PairCost s (fun x => codes (schedule ord x) (S x) (.inl (p x))) := by
  let T := fun x => Bool × Fin (groups (I x))
  let F := fun x (u : DividerTree.Support (groups (I x))) => codes (schedule ord x) (S x) (.inl u)
  suffices d : PairCost s (fun x => F x (Serial.opt.symm (Serial.opt (p x)))) by
    simpa only [Equiv.symm_apply_apply] using d
  apply PairCost.bySum (A:=T) (C:=fun _ => Fin 1) (v:=fun x => Serial.opt (p x)) w
    (fun x z => F x (Serial.opt.symm z))
  · let c := Serial.labels T
    have g : Computes (Computes.extend s c) (fun y => pairWords [y.2.1] (Emit.ones y.2.2.val)) :=
      Computes.inner s c
    apply PairCost.byBit (b:=fun y : Sigma T => y.2.1) g.fst (fun y b => F y.1 (some (b,y.2.2)))
    intro b
    exact cut_cost (I:=fun y : Sigma T => I y.1) (h.weaken c) (fun y => ord y.1)
      (fun y => S y.1) (a.lift Sigma.fst (Computes.outer s c)) b (fun y => y.2.2) g.snd
  · let u := Computes.extend s (Serial.labels (fun _ : Ω => Fin 1))
    exact (show PairCost u (fun _ => (0,0)) from ⟨Count.const u 0,Count.const u 0⟩).change
      fun y => (codes_root (schedule ord y.1) (S y.1)).symm

theorem blade_codes {p : ∀ x, Blade (I x)} (w : Computes s (fun x => Serial.code (p x))) :
    PairCost s (fun x => codes (schedule ord x) (S x) (.inr (p x))) := by
  let L := fun x => Row (I x)
  let R := fun x => Col (I x)
  apply PairCost.bySum (A:=L) (C:=R) (v:=p) w
    (fun x z => codes (schedule ord x) (S x) (.inr z))
  · let c := Serial.labels L
    exact mountL_cost (I:=fun y : Sigma L => I y.1) (h.weaken c) (fun y => ord y.1)
      (fun y => S y.1) (a.lift Sigma.fst (Computes.outer s c)) (fun y => y.2) (Computes.inner s c)
  · let c := Serial.labels R
    exact mountR_cost (I:=fun y : Sigma R => I y.1) (h.weaken c) (fun y => ord y.1)
      (fun y => S y.1) (a.lift Sigma.fst (Computes.outer s c)) (fun y => y.2) (Computes.inner s c)

#print axioms support_codes
#print axioms blade_codes
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
