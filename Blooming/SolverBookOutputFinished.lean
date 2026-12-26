import SolverBookOutputEdge
import SolverBookOutputDistinct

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

open Clear.Order.Layout (face decode)
open CutBook
variable {r δ t : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)
    {F : ∀ x, CutBook (I x)}

def assemble (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (a : Scalar s r) (c : Scalar s δ) (w : Scalar s t)
    (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140) (p : Inventory s I F) :
    Plan s (fun x => Tag (I x))
      (fun x => (F x).start (S x) (T x) (z x) (t x))
      (fun x => (F x).stop (S x) (T x) (z x)) := by
  have y := sides h ord S T a w l m (p.read h ord S T z a c)
  have b := edgeCosts h ord S T z a w l m p
  refine Plan.listed (all h ord (borders h)) ?_ ?_
  · exact combined (I:=I) (U:=fun x => Boundary (I x))
      (g:=fun x => (F x).start (S x) (T x) (z x) (t x)) y.1 b.1
  exact combined (I:=I) (U:=fun x => Boundary (I x))
    (g:=fun x => (F x).stop (S x) (T x) (z x)) y.2 b.2

#print axioms assemble
end TriangleTree.Book.Output
