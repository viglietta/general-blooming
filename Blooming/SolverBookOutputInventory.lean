import SolverBookOutputClips
import SolverBookOutputSurface
import SolverBookOutputBorder

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 235000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clear.Order.Layout (face decode)
open CutBook
variable {r δ t : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)
    {F : ∀ x, CutBook (I x)}

structure Inventory (s : Ω → Word) (I : ∀ x, SingleCut.Instance (n x))
    (F : ∀ x, CutBook (I x)) : Prop where
  rows : Intervals s (fun x => A (I x)) (fun x => (F x).rows)
  cols : Intervals s (fun x => B (I x)) (fun x => (F x).cols)
  left : Marks s (fun x => Fintype.card (A (I x))) (fun x => (F x).left)
  right : Marks s (fun x => Fintype.card (B (I x))) (fun x => (F x).right)

include h in
theorem borders : Listed s (fun x => Boundary (I x)) :=
  ((Listed.fin (Serial.board h).1.card).sum (Listed.bool s)).sum
    ((Listed.fin (Serial.board h).2.1.card).sum (Listed.bool s))

variable (p : Inventory s I F)
include p

include h ord a c in
theorem Inventory.read :
    Parts s I (fun x => (F x).main (S x) (T x) (z x)) :=
  by
    constructor
    · exact rowMaterial (b:=fun x => (F x).rows) h ord S T z a c p.rows
    · exact colMaterial (b:=fun x => (F x).cols) h ord S T z a c p.cols
    · exact p.left.hub .left
    · exact p.right.hub .right
    · exact p.left.wings .left
    · exact p.right.wings .right

theorem Inventory.rowEdge :
    PageData (family s (fun x => RowEdge (I x)))
      (fun y => (F y.1).edge (.inl y.2)) :=
  p.left.more .left

theorem Inventory.colEdge :
    PageData (family s (fun x => ColEdge (I x)))
      (fun y => (F y.1).edge (.inr y.2)) :=
  p.right.more .right

#print axioms borders
#print axioms Inventory.read
#print axioms Inventory.rowEdge
#print axioms Inventory.colEdge
end TriangleTree.Book.Output
