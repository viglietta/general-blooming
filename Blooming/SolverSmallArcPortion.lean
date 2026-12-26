import SolverSmallRemoteSides
import SolverSmallArcWrite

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
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)

open SaddleKin (Side)

open FanSample
open Book.Clear.Windows (Limits Phase)

inductive Portion where
  | all | near | flat

namespace Portion

def start (r u : ℝ) : Portion → ℝ
  | .flat => u
  | _ => -(r^10)/2

def stop (r u : ℝ) : Portion → ℝ
  | .near => min u (r^10/2)
  | _ => u

def times (r u : ℝ) (b : Portion) := Set.Icc (start r u b) (stop r u b)
variable {r u v x y : ℝ} {b : Portion}

theorem limits (a : -(r^10) ≤ 2*u) (h : x ∈ times r u b) : Limits r u x := by
  rcases b with _|_|_ <;> simp only [times,start,stop,Set.mem_Icc,le_min_iff] at h <;>
    constructor <;> linarith only [a,h]

theorem whole (k : Limits r u x) : x ∈ times r u .all :=
  ⟨by change -(r^10)/2 ≤ x; linarith only [k.1],k.2⟩

theorem boxes (a : Limits r u x) (b : Limits r v y) (e : Phase r u x y) :
    ∃ m n, x ∈ times r u m ∧ y ∈ times r v n ∧
      ∀ p ∈ times r u m, ∀ q ∈ times r v n, Phase r u p q := by
  rcases e with k|k
  · refine ⟨.all,.near,whole a,⟨(whole b).1,le_min b.2 ?_⟩,?_⟩
    · linarith only [k,le_abs_self y]
    intro p hp q hq
    simp only [times,start,stop,Set.mem_Icc,le_min_iff] at hq
    left
    rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),max_le_iff]
    constructor <;> linarith only [hq]
  refine ⟨.flat,.all,⟨k.ge,k.le⟩,whole b,?_⟩
  exact fun _ h _ _ => .inr (le_antisymm h.2 h.1)

variable {R U : X → ℝ}
theorem start_data (A : Scalar s R) (B : Scalar s U) (b : Portion) :
    Scalar s (fun x => start (R x) (U x) b) := by
  cases b
  · exact (A.pow 10).neg.div (Scalar.numeral s 2)
  · exact (A.pow 10).neg.div (Scalar.numeral s 2)
  exact B

theorem stop_data (A : Scalar s R) (B : Scalar s U) (b : Portion) :
    Scalar s (fun x => stop (R x) (U x) b) := by
  cases b
  · exact B
  · exact min_read B ((A.pow 10).div (Scalar.numeral s 2))
  exact B

#print axioms boxes
end Portion

end SweepTest
end TriangleTree.SmallTest
