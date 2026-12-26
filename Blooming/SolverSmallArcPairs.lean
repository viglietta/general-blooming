import SolverSmallArcFar
import SolverTriangularSerialPair

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

abbrev Read (s : X → Word) {A : X → Type} [∀ x, Layout (A x)]
    (p : ∀ x, A x → Stroke J) :=
  ∀ j, Scalar (Computes.extend s (labels A)) (fun x => (p x.1 x.2).encode j)

def bound (p q : Stroke J) (d : ℝ) :=
  IsCompact (domain p.interval) → IsCompact (domain q.interval) →
    Disjoint (swept p) (swept q) → farApart p q d

variable [Fintype J] {B : X → Type} [∀ x, Layout (B x)] [∀ x, SerialTag (B x)]
theorem pairs (L : Listed s A) (K : Listed s B) {p : ∀ x, A x → Stroke J}
    {q : ∀ x, B x → Stroke J} (a : Read s p) (b : Read s q) :
    ∃ d : X → ℝ, Scalar s d ∧ ∀ x, 0 < d x ∧ ∀ i j, bound (p x i) (q x j) (d x) := by
  let F := fun x => A x × B x
  let z := fun x (ij : F x) => joined (p x ij.1) (q x ij.2)
  have h (j : Inputs J) : Scalar (Computes.extend s (labels F)) (fun x => z x.1 x.2 j) := by
    have src := Computes.outer s (labels F)
    have w := Computes.inner s (labels F)
    rcases j with ⟨_|_,k⟩
    · exact (a k).lift (fun x : Sigma F => ⟨x.1,x.2.1⟩) (src.pair w.fst)
    exact (b k).lift (fun x : Sigma F => ⟨x.1,x.2.2⟩) (src.pair w.snd)
  obtain ⟨t,r,e⟩ := family (A:=F) (z:=z) local_test (L.prod K) h
  exact ⟨t,r,fun x => ⟨(e x).1,fun i j y w v =>
    quantitative y w v ((e x).2 (i,j) _ (e x).1 le_rfl)⟩⟩

#print axioms pairs

end SweepTest
end TriangleTree.SmallTest
