import PrecisionPitch
import IntegerTriangleAxis

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane
open Comparisons Comparisons.Wing Comparisons.Pattern Book.Attach Scale
open Crossing.Canonical
open scoped Classical
set_option maxHeartbeats 560000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


open SaddleMount.TrianglePair (vertical)
open Attach.Backbone

theorem angle_pair {r : ℝ} {a b : SaddleKin.V} (H : Backbone r a b) {q : ℚ} (p : r = (q:ℝ)) :
    let u := Clear.startAngle a b ((r^140/2)/span a b)
    Real.sin u = ↑(Clear.rationalSin (q^140/2)) ∧ Real.cos u = ↑(Clear.rationalCos (q^140/2)) := by
  subst r
  exact Clear.rational_scale H

theorem exact_angles (h : Computes s (fun x => NCLWord.encode (I x))) :
    ∃ a b : X → ℚ, PairedInteger.Q s a ∧ PairedInteger.Q s b ∧ ∀ i,
      Real.sin (angle (I i)) = (a i:ℝ) ∧ Real.cos (angle (I i)) = (b i:ℝ) ∧
      a i ^ 2 + b i ^ 2 = 1 := by
  obtain ⟨q,g,p⟩ := exact_parameter h
  have t := (g.pow 140).div (PairedInteger.Q.const s 2)
  have w := (PairedInteger.Q.const s 1).add (t.pow 2)
  refine ⟨fun i => Clear.rationalSin (q i^140/2),fun i => Clear.rationalCos (q i^140/2),
    ((PairedInteger.Q.const s 2).mul t).div w,((PairedInteger.Q.const s 1).sub (t.pow 2)).div w,
    fun i => ?_⟩
  have g : Real.sin (angle (I i)) = ↑(Clear.rationalSin (q i^140/2)) ∧
      Real.cos (angle (I i)) = ↑(Clear.rationalCos (q i^140/2)) :=
    angle_pair (binding (I i) (Crossing.Canonical.left (I i)) (Crossing.Canonical.right (I i))) (p i)
  refine ⟨g.1,g.2,?_⟩
  have u := Real.sin_sq_add_cos_sq (angle (I i))
  rw [g.1,g.2] at u
  exact_mod_cast u

#print axioms exact_angles
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
