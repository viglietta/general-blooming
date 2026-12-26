import SolverBookOutputClips
import SolverSampleLayoutClip

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clear.Order.Layout (clipL clipR)
variable {r δ t : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)
    (w : Scalar s t) (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140)

include h a

theorem chosen_rows : Intervals s (fun x => A (I x)) (fun x => clipL (I x) (S x)) := by
  let d := labels (fun x => A (I x))
  have u := (a.lift Sigma.fst (Computes.outer s d)).pow 143
  have k := orderL_read (h.weaken d) (i:=fun y => y.2) (Computes.inner s d)
  exact ⟨Scalar.branch (Count.eq k (Count.const _ 0)) (Scalar.zero _) u,(Scalar.one _).sub u⟩

theorem chosen_cols : Intervals s (fun x => B (I x)) (fun x => clipR (I x) (T x)) := by
  let d := labels (fun x => B (I x))
  have u := (a.lift Sigma.fst (Computes.outer s d)).pow 143
  have k := orderR_read (h.weaken d) (i:=fun y => y.2) (Computes.inner s d)
  have b := Scalar.branch (Count.eq k (Count.const _ 0)) (Scalar.zero _) u
  exact ⟨(Scalar.one _).sub ((Scalar.one _).sub u),(Scalar.one _).sub b⟩

#print axioms chosen_rows
#print axioms chosen_cols
end TriangleTree.Book.Output
