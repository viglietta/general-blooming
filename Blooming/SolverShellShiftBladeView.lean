import SolverShellShiftBladeSource
import SolverShellShiftTileCode
import SolverShellShiftRawHead
import SolverShellShiftView

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

def tileView {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I)
    (S : Scale I r D) (q : Blade I → ℝ) (t : Tile I) : View :=
  ⟨_,(Z.sheet S q t).outline,Z.rawHead S q t⟩

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ} {i : ∀ x, Blade (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (q : ∀ x, Blade (I x) → ℝ)
    (a : Scalar s r) (d : Scalar s D)
include h a d

theorem bladeView (w : Computes s (fun x => Serial.code (i x))) :
    View.Data s (fun x => tileView (schedule ord x) (S x) (q x) (.inr (i x))) := by
  apply View.bySum (A:=fun x => Row (I x)) (B:=fun x => Col (I x)) (v:=i) w
    (fun x z => tileView (schedule ord x) (S x) (q x) (.inr z))
  · let c := Serial.labels (fun x => Row (I x))
    have f := Computes.outer s c
    exact shapeL (I:=fun y : Σ x, Row (I x) => I y.1) (l:=fun y => y.2)
      (h.weaken c) (fun y => ord y.1) (fun y => S y.1)
      (a.lift Sigma.fst f) (d.lift Sigma.fst f) (Computes.inner s c)
  let c := Serial.labels (fun x => Col (I x))
  have f := Computes.outer s c
  exact shapeR (I:=fun y : Σ x, Col (I x) => I y.1) (k:=fun y => y.2)
    (h.weaken c) (fun y => ord y.1) (fun y => S y.1)
    (a.lift Sigma.fst f) (d.lift Sigma.fst f) (Computes.inner s c)

#print axioms bladeView
end FreeNet.Distributed.Twelve.ShellScale.Code
