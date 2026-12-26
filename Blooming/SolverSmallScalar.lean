import SolverSmallRow
import SolverShellShiftCount

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

theorem intCost (s : X → Word) (i : ℤ) : Scalar s (fun _ => (i:ℝ)) := by
  cases i with
  | ofNat n => exact (Scalar.natural (Count.const s n)).change (by intro; simp)
  | negSucc n => exact (Scalar.natural (Count.const s (n+1))).neg.change (by intro; simp)

theorem absolute (h : Scalar s f) : Scalar s (fun x => |f x|) :=
  (h.pow 2).sqrt.change fun _ => Real.sqrt_sq_eq_abs _

theorem series {g : X → ℕ → ℝ} (h : ∀ i, Scalar s (fun x => g x i)) (n : ℕ) :
    Scalar s (fun x => ∑ i ∈ range n, g x i) := by
  induction n with
  | zero => simpa using Scalar.zero s
  | succ n ih => exact (ih.add (h n)).change fun _ => (sum_range_succ _ _).symm

theorem product {g : X → ℕ → ℝ} (h : ∀ i, Scalar s (fun x => g x i)) (n : ℕ) :
    Scalar s (fun x => ∏ i ∈ range n, g x i) := by
  induction n with
  | zero => simpa using Scalar.one s
  | succ n ih => exact (ih.mul (h n)).change fun _ => (prod_range_succ _ _).symm

#print axioms series
#print axioms absolute
end TriangleTree.SmallTest
