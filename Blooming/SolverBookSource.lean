import SolverBookRail
import SolverBookDesign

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

variable {k : ℕ} {K : SingleCut.Instance k} {a : ℝ}

def leftChain (S : Space a (Fintype.card (A K))) :=
  (rows K).track S (sign .left)

def rightChain (S : Space a (Fintype.card (B K))) :=
  (cols K).track S (sign .right)

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r : Ω → ℝ} (h : Computes s (fun x => NCLWord.encode (I x)))

include h

theorem readL (ord : ∀ x, Serial.Policy (I x)) (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (u : Scalar s r) {i : ∀ x, A (I x)} (w : Computes s (fun x => code (i x))) :
    RailData s (fun x => leftChain (K:=I x) (S x)) .left r
      (fun x => (orderL (I x) (i x)).val) :=
  (rows_read h ord).rail .left S u (orderL_read h (i:=i) w)

theorem readR (S : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (u : Scalar s r) {i : ∀ x, B (I x)} (w : Computes s (fun x => code (i x))) :
    RailData s (fun x => rightChain (K:=I x) (S x)) .right r
      (fun x => (orderR (I x) (i x)).val) :=
  (cols_read h).rail .right S u (orderR_read h (i:=i) w)

#print axioms readL
#print axioms readR
end TriangleTree.Book.Attach
