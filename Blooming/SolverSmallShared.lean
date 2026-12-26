import SolverSmallTwo
import SolverTriangularSerialPair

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

open SaddleShell (Point)
set_option synthInstance.maxSize 512
variable {J : Type} [Fintype J]

def ReadPoints (s : X → Word) {A : X → Type} [∀ x, Layout (A x)]
    (p : ∀ x, A x → J → Point) : Prop :=
  ∀ j a, Scalar (Computes.extend s (labels A)) (fun x => coord (p x.1 x.2 j) a)

def Certified (p q : J → Point) (t : ℝ) :=
  (∃ d > 0, ClearAt p q d) → ClearAt p q t

theorem shared (L : Listed s A) {p q : ∀ x, A x → J → Point}
    (a : ReadPoints (A:=A) s p) (b : ReadPoints (A:=A) s q) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ i j, Certified (p x i) (q x j) (t x) := by
  let F := fun x => A x × A x
  let z := fun x (ij : F x) => pairData (p x ij.1) (q x ij.2)
  have h (j : Param J) : Scalar (Computes.extend s (labels F)) (fun x => z x.1 x.2 j) := by
    have src := Computes.outer s (labels F)
    have pairs := Computes.inner s (labels F)
    rcases j with ⟨_|_,k,c⟩
    · exact (a k c).lift (fun x : Sigma F => ⟨x.1,x.2.1⟩) (src.pair pairs.fst)
    exact (b k c).lift (fun x : Sigma F => ⟨x.1,x.2.2⟩) (src.pair pairs.snd)
  obtain ⟨t,r,e⟩ := family (A:=F) (z:=z) two_test (L.prod L) h
  exact ⟨t,r,fun x => ⟨(e x).1,fun i j => clear_at ((e x).2 (i,j) _ (e x).1 le_rfl)⟩⟩

#print axioms shared

end TriangleTree.SmallTest
