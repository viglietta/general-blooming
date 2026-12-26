import SolverSmallPrice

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

variable {a b c d : X → Point} {t : X → ℝ}

theorem basis_read (e : Scalar s t) : Spatial s (fun x => basis (t x)) := by
  have u := e.sub (Scalar.one s)
  have v := e.sub (Scalar.numeral s 2)
  have w := e.sub (Scalar.numeral s 3)
  exact ⟨((e.mul v).mul w).div (Scalar.numeral s 2),
    ((e.mul u).mul w).neg.div (Scalar.numeral s 2),
    ((e.mul u).mul v).div (Scalar.numeral s 6)⟩

theorem curve_read (u : Spatial s a) (v : Spatial s b) (w : Spatial s c)
    (z : Spatial s d) (e : Scalar s t) :
    Spatial s (fun x => curve (a x) (b x) (c x) (d x) (t x)) := by
  have h := basis_read e
  exact u.sum ((((v.diff u).mul h.fst).sum ((w.diff u).mul h.snd)).sum ((z.diff u).mul h.thd))

omit [∀ x, SerialTag (A x)] in theorem reference_read (m : MarkData s M) (h : OnSites s p) :
    OnSites s (fun x => (M x).reference (p x)) := by
  have r := Computes.outer s (labels A)
  have aux (i : ∀ x, A x) (w : Computes s (fun x => code (i x))) :
      Spatial (Computes.extend s (labels A)) (fun y => p y.1 (i y.1)) :=
    OnSites.select (p:=p) h Sigma.fst r (fun y => i y.1) (w.weaken (labels A))
  exact curve_read (aux (fun x => (M x).a) m.first) (aux (fun x => (M x).b) m.second)
    (aux (fun x => (M x).c) m.third) (aux (fun x => (M x).d) m.fourth) m.atPoint

#print axioms reference_read

end TriangleTree.SmallTest
