import SolverSmallUniform
import SolverSmallCompile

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

variable {J : Type} [Finite J]

def insertScale (z : J → ℝ) (t : ℝ) : Option J → ℝ
  | none => t
  | some i => z i

theorem family {Q : (Option J → ℝ) → Prop} (q : Test Q)
    (E : Listed s A) {z : ∀ x, A x → J → ℝ}
    (h : ∀ j, Scalar (Computes.extend s (labels A)) (fun x => z x.1 x.2 j)) :
    ∃ b : X → ℝ, Scalar s b ∧ ∀ x, 0 < b x ∧ ∀ i t, 0 < t → t ≤ b x →
      ((∀ᶠ u in 𝓝[>] (0:ℝ), Q (insertScale (z x i) u)) ↔ Q (insertScale (z x i) t)) := by
  let : Fintype J := Fintype.ofFinite J
  let k := Fintype.card J
  let e : J ≃ Fin k := Fintype.equivFin J
  let v := fun (w : Option (Fin k) → ℝ) => w ∘ Option.map e
  obtain ⟨D⟩ := compile (q.substitute (v:=v) (fun i => Poly.arg _))
  let y := fun x i => z x i ∘ e.symm
  obtain ⟨b,w,p⟩ := uniform (s:=s) (A:=A) (z:=y) D E (fun j => h (e.symm j))
  have m (u : J → ℝ) (t : ℝ) : v (packed (u ∘ e.symm) t) = insertScale u t := by
    funext j
    cases j <;> simp [v,packed,insertScale]
  refine ⟨b,w,fun x => ⟨(p x).1,fun i t r l => ?_⟩⟩
  simpa only [y,m] using (p x).2 i t r l

#print axioms family

end TriangleTree.SmallTest
