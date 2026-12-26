import SolverBookRanks
import SolverBookRead
import SolverTriangularSerialWingPlanRead
import SolverTriangularSerialWingOrderReads

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)

open Comparisons Comparisons.Pattern Comparisons.Wing

variable {k : ℕ} (K : SingleCut.Instance k)

def rows : Incidence (Edge (links K)) (Fintype.card (A K)) :=
  left (plan K) (orderL K)

def cols : Incidence (Edge (links K)) (Fintype.card (B K)) :=
  right (plan K) (orderR K)

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))

include h

theorem uniform :
    Scalar s (fun x => (Fintype.card (Edge (links (I x))) : ℝ)⁻¹) :=
  ((Scalar.one s).div (Scalar.natural (edgeList (links_read h)).card)).change
    fun _ => one_div _

theorem rows_read (ord : ∀ x, Serial.Policy (I x)) :
    Access s (fun x => rows (I x)) := by
  let t := labels (fun x => Edge (links (I x)))
  have u := h.weaken t
  have v := left_read u (fun y => ord y.1) (e:=fun y => y.2) (Computes.inner s t)
  exact ⟨edgeList (links_read h),
    orderL_read u (i:=fun y => (plan (I y.1)).l y.2) v,
    (uniform h).lift Sigma.fst (Computes.outer s t)⟩

theorem cols_read : Access s (fun x => cols (I x)) := by
  let t := labels (fun x => Edge (links (I x)))
  have u := h.weaken t
  have v := right_read u (e:=fun y => y.2) (Computes.inner s t)
  exact ⟨edgeList (links_read h),
    orderR_read u (i:=fun y => (plan (I y.1)).r y.2) v,
    (uniform h).lift Sigma.fst (Computes.outer s t)⟩

#print axioms rows_read
#print axioms cols_read
end TriangleTree.Book.Attach
