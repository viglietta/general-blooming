import SolverShellShiftSupportView

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open DividerTree (Support)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ} {t : ∀ x, Tile (I x)}

theorem tileShape (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (q : ∀ x, Blade (I x) → ℝ)
    (a : Scalar s r) (d : Scalar s D) (w : Computes s (fun x => Serial.code (t x))) :
    ShapeData s (fun x => ((schedule ord x).sheet (S x) (q x) (t x)).outline)
      (fun x => (schedule ord x).rawHead (S x) (q x) (t x)) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  apply View.bySum (A:=A) (B:=B) (v:=t) w (fun x z => tileView (schedule ord x) (S x) (q x) z)
  · let c := Serial.labels A
    exact supportView (I:=fun y : Sigma A => I y.1) (p:=fun y => y.2) (h.weaken c)
      (fun y => ord y.1) (fun y => S y.1) (fun y => q y.1)
      (a.lift Sigma.fst (Computes.outer s c)) (Computes.inner s c)
  let c := Serial.labels B
  have e := Computes.outer s c
  exact bladeView (I:=fun y : Sigma B => I y.1) (i:=fun y => y.2) (h.weaken c)
    (fun y => ord y.1) (fun y => S y.1) (fun y => q y.1)
    (a.lift Sigma.fst e) (d.lift Sigma.fst e) (Computes.inner s c)

#print axioms tileShape
end FreeNet.Distributed.Twelve.ShellScale.Code
