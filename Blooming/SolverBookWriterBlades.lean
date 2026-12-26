import SolverBookWriterBar

noncomputable section
namespace TriangleTree.Book.Clear.Writer
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open SaddleKin (V Side coords)
open Comparisons Comparisons.Wing FanSample Attach
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r t : Ω → ℝ} {P : Ω → V} {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (a : Scalar s r) (u : Computes s (fun x => Serial.code (i x)))
    (v : Computes s (fun x => Serial.code (j x)))

include h a
variable (p : VectorData s P)

include ord u in
theorem rowTurn (w : Scalar s t) (p : VectorData s P) :
    VectorData s (fun x => leftAt (S x) (i x) (t x) (P x)) := by
  have b := row h ord S a (i:=i) u
  exact (b.axis .left).motion (b.hinge .left) w p

include v in
theorem colTurn (w : Scalar s t) (p : VectorData s P) :
    VectorData s (fun x => rightAt (T x) (j x) (t x) (P x)) := by
  have b := col h T a (j:=j) v
  exact (b.axis .right).motion (b.hinge .right) w p

include ord u in
theorem rowFlat : Scalar s (fun x => stopL (S x) (i x)) :=
  (row h ord S a (i:=i) u).flat .left

include v in
theorem colFlat : Scalar s (fun x => stopR (T x) (j x)) :=
  (col h T a (j:=j) v).flat .right

include ord p

include u in
theorem rowStart :
    VectorData s (fun x => leftAt (S x) (i x)
      (Front.dial (r x) (home (I x)) (.inl (i x))) (P x)) :=
  rowTurn h ord S a (i:=i) u (dialL h a (i:=i) u) p

include v in
theorem colStart :
    VectorData s (fun x => rightAt (T x) (j x)
      (Front.dial (r x) (home (I x)) (.inr (j x))) (P x)) :=
  colTurn h T a (j:=j) v (dialR h ord a (j:=j) v) p

include u in
theorem rowEnd :
    VectorData s (fun x => leftAt (S x) (i x) (stopL (S x) (i x)) (P x)) :=
  rowTurn h ord S a (i:=i) u (rowFlat h ord S a (i:=i) u) p

include v in
omit ord in
theorem colEnd :
    VectorData s (fun x => rightAt (T x) (j x) (stopR (T x) (j x)) (P x)) :=
  colTurn h T a (j:=j) v (colFlat h T a (j:=j) v) p

#print axioms rowStart
#print axioms colEnd
end TriangleTree.Book.Clear.Writer
