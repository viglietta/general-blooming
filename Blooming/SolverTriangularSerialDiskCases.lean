import SolverTriangularSerialFrames

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512

open Paired Bridge DividerTree
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
variable {r D σ : Ω → ℝ}

theorem diskCases {Z : ∀ x, Scheme (I x)} {S : ∀ x, Scale (I x) (r x) (D x)}
    {A B : Ω → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)] {v : ∀ x, A x ⊕ B x}
    (h : Computes s (fun x => code (v x))) (f : ∀ x, A x ⊕ B x → Tile (I x))
    (a : Disk (Computes.extend s (labels A)) (fun y => Z y.1) (fun y => S y.1)
      (fun y => σ y.1) (fun y => f y.1 (.inl y.2)))
    (b : Disk (Computes.extend s (labels B)) (fun y => Z y.1) (fun y => S y.1)
      (fun y => σ y.1) (fun y => f y.1 (.inr y.2))) :
    Disk s Z S σ (fun x => f x (v x)) := by
  constructor
  · exact frameCases (A:=A) (B:=B) (v:=v) h
      (fun x k => sheetFrame (Z x) (S x) (f x k)) a.sheet b.sheet
  · constructor
    intro p hp
    have hp' {C : Ω → Type} [∀ x, Layout (C x)] :
        PointData (Computes.extend s (labels C)) (fun y => p y.1) :=
      ⟨hp.fst.lift Sigma.fst (Computes.outer s _),hp.snd.lift Sigma.fst (Computes.outer s _)⟩
    exact PointData.sumCases (A:=A) (B:=B) (v:=v) h
      (fun x k => ((Z x).sheet (S x) (Front.finish (Z x) (S x)) (f x k)).chart.f (p x))
      (a.chart.map _ (hp' (C:=A))) (b.chart.map _ (hp' (C:=B)))
  · exact frameCases (A:=A) (B:=B) (v:=v) h
      (fun x k => (Z x).frame (S x) (f x k)) a.frame b.frame
  · let g := fun x k =>
      (Z x).angle (S x) (σ x) (Front.dial (r x) (home (I x))) (f x k)
    exact ⟨Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x k => Real.cos (g x k))
      a.phase.c b.phase.c, Scalar.sumCases (A:=A) (B:=B) (v:=v) h
      (fun x k => Real.sin (g x k)) a.phase.u b.phase.u⟩

#print axioms diskCases
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
