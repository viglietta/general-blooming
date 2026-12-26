import SolverBookDesign
import SolverWingPaint

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Comparisons.Pattern Crossing
open scoped Classical
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 512

private theorem small {u v : ℕ} (h : 1 ≤ u) (b : 1 ≤ v) :
    (u : ℝ)⁻¹ / (4*(v : ℝ)) ≤ 1/4 := by
  have x : 1 ≤ (u:ℝ) := by exact_mod_cast h
  have y : 1 ≤ (v:ℝ) := by exact_mod_cast b
  have z := one_div_le_one_div_of_le zero_lt_one x
  rw [one_div,one_div_one] at z
  exact (div_le_iff₀ (by linarith only [y] : 0 < 4*(v:ℝ))).mpr (by linarith only [y,z])

theorem quota_eq {n : ℕ} (I : SingleCut.Instance n) :
    quota I = (plan I).margin := by
  unfold quota
  apply min_eq_left
  rw [Wing.margin]
  exact small (Fintype.card_pos_iff.mpr ⟨.inl 0⟩) (by omega)

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))
include h

theorem quota_read : Scalar s (fun x => quota (I x)) := by
  have k := Count.add (Count.mul (Count.const _ 4) (links_read h)) (Count.const _ 2)
  apply ((Attach.uniform h).div ((Scalar.numeral s 4).mul (Scalar.natural k))).change
  intro x
  rw [quota_eq,Wing.margin]

theorem paint_read {r : Ω → ℝ} (a : Scalar s r) : Scalar s (fun x => paint (I x) (r x)) :=
  ((quota_read h).mul a).div (Scalar.numeral s 4)

#print axioms quota_read
#print axioms paint_read
end TriangleTree.Book.Output
