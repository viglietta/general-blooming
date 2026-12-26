import SolverSmallCurve

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open Deform
open SaddleShell (Point)
open SaddleKin (point)
open Serial (code)
set_option synthInstance.maxSize 512
variable {M : ∀ x, Marks (A x)} {p q : ∀ x, A x → Point}

variable [∀ x, Fintype (A x)] {d ε : X → ℝ}

theorem adjust_read (L : Listed s A) (a : OnSites s p) (b : OnSites s q)
    (r : Scalar s ε) :
    OnSites s (fun x => adjusted (p x) (q x) (ε x)) := by
  have u := price_read L (p:=p) (q:=q) a b
  have v := ((r.div ((Scalar.one s).add r)).div u).lift Sigma.fst (Computes.outer s (labels A))
  have y : Spatial (Computes.extend s (labels A)) (fun y => p y.1 y.2) := a
  have z : Spatial (Computes.extend s (labels A)) (fun y => q y.1 y.2) := b
  exact y.sum ((z.diff y).mul v)

theorem position_read (L : Listed s A) (a : OnSites s p) (m : MarkData s M)
    (g : Scalar s d) (r : Scalar s ε) :
    OnSites s (fun x => (M x).position (p x) (d x) (ε x)) :=
  adjust_read L (p:=p) (q:=fun x => (M x).reference (p x)) a
    (reference_read (p:=p) m a) (min_read (g.div (Scalar.numeral s 4)) r)

#print axioms position_read

end TriangleTree.SmallTest
