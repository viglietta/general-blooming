import SolverSmallSelect
import SolverSmallList
import SolverTriangularSerial

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

theorem bundle (E : Listed s A) {r : ∀ x, A x → ℝ}
    (p : ∀ x i, 0 < r x i)
    (w : Scalar (Computes.extend s (labels A)) (fun x => r x.1 x.2)) :
    ∃ b : X → ℝ, Scalar s b ∧ ∀ x, 0 < b x ∧ ∀ i, b x < r x i := by
  have u := Scalar.list_sum (f:=fun x i => 1 / r x i)
    (c:=labels A) (l:=fun x => list (A x)) E.words ((Scalar.one _).div w)
  exact ⟨fun x => below (r x) (list (A x)),(Scalar.one s).div ((Scalar.one s).add u),
    fun x => ⟨below_pos (p x) _,fun i => less (p x) _ i (Serial.total i)⟩⟩

theorem uniform {k : ℕ} {Q : (Fin k → ℝ) → ℝ → Prop}
    (D : Scheme Q) (E : Listed s A) {z : ∀ x, A x → Fin k → ℝ}
    (h : ∀ j, Scalar (Computes.extend s (labels A)) (fun x => z x.1 x.2 j)) :
    ∃ b : X → ℝ, Scalar s b ∧ ∀ x, 0 < b x ∧ ∀ i t, 0 < t → t ≤ b x →
      ((∀ᶠ u in 𝓝[>] (0:ℝ), Q (z x i) u) ↔ Q (z x i) t) := by
  obtain ⟨r,w,v⟩ := select (X:=Σ x, A x) (s:=Computes.extend s (labels A)) (z:=fun x => z x.1 x.2) D h
  obtain ⟨b,g,a⟩ := bundle (A:=A) (s:=s) (r:=fun x i => r ⟨x,i⟩) E (fun x i => (v ⟨x,i⟩).1) w
  exact ⟨b,g,fun x => ⟨(a x).1,fun i t q f =>
    (v ⟨x,i⟩).2 t ⟨q,f.trans_lt ((a x).2 i)⟩⟩⟩

#print axioms uniform
end TriangleTree.SmallTest
