import SolverShellShiftBladeView
import SolverShellShiftSupportCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open DividerTree (Support)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ} {p : ∀ x, Support (groups (I x))}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (q : ∀ x, Blade (I x) → ℝ)
    (a : Scalar s r)
include h a

theorem hubView :
    View.Data s (fun x => tileView (schedule ord x) (S x) (q x) (.inl none)) := by
  let z := addressBook h
  apply TrailData.loop (P:=fun x => ((schedule ord x).baseSheet (S x) none).outline)
    (i:=fun x => (schedule ord x).supportHead (S x) none)
    (fun x => (schedule ord x).supportLoop (S x) none)
    (fun x => (schedule ord x).supportHead_eq (S x) none)
  intro Y u f g
  exact (z.lift f g).hub (fun y => (ord (f y)).blocks) (fun y => S (f y)) (a.lift f g)

theorem wingView (d : Bool) (i : ∀ x, Fin (groups (I x))) (v : Count s (fun x => (i x).val)) :
    View.Data s (fun x => tileView (schedule ord x) (S x) (q x) (.inl (some (d,i x)))) := by
  let z := addressBook h
  apply TrailData.loop (P:=fun x => ((schedule ord x).baseSheet (S x) (some (d,i x))).outline)
    (i:=fun x => (schedule ord x).supportHead (S x) (some (d,i x)))
    (fun x => (schedule ord x).supportLoop (S x) (some (d,i x)))
    (fun x => (schedule ord x).supportHead_eq (S x) (some (d,i x)))
  intro Y u f g
  exact (z.lift f g).wing (fun y => (ord (f y)).blocks) (fun y => S (f y)) (a.lift f g)
    (fun y => i (f y)) (v.lift f g) d

theorem supportView (w : Computes s (fun x => Serial.code (p x))) :
    View.Data s (fun x => tileView (schedule ord x) (S x) (q x) (.inl (p x))) := by
  let B := fun x => Bool × Fin (groups (I x))
  let W := fun x (v : Support (groups (I x))) => tileView (schedule ord x) (S x) (q x) (.inl v)
  suffices t : View.Data s (fun x => W x (Serial.opt.symm (Serial.opt (p x)))) by
    simpa only [Equiv.symm_apply_apply] using t
  apply View.bySum (A:=B) (B:=fun _ => Fin 1) (v:=fun x => Serial.opt (p x)) w
    (fun x z => W x (Serial.opt.symm z))
  · let c := Serial.labels B
    have g : Computes (Computes.extend s c) (fun y => pairWords [y.2.1] (Bridge.Emit.ones y.2.2.val)) :=
      Computes.inner s c
    apply View.byBit (b:=fun y : Sigma B => y.2.1) g.fst
      (fun y d => W y.1 (some (d,y.2.2)))
    intro d
    exact wingView (I:=fun y : Sigma B => I y.1) (h.weaken c) (fun y => ord y.1)
      (fun y => S y.1) (fun y => q y.1) (a.lift Sigma.fst (Computes.outer s c)) d
      (fun y => y.2.2) g.snd
  let c := Serial.labels (fun _ : Ω => Fin 1)
  exact hubView (I:=fun y : Σ _ : Ω, Fin 1 => I y.1) (h.weaken c) (fun y => ord y.1)
    (fun y => S y.1) (fun y => q y.1) (a.lift Sigma.fst (Computes.outer s c))

#print axioms supportView
end FreeNet.Distributed.Twelve.ShellScale.Code
