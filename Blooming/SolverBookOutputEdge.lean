import SolverBookOutputMotion
import SolverBookOutputInventory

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
variable (w : Scalar s t) (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140)
    (p : Inventory s I F)

include h ord a w l m p

theorem edgeCosts :
    PageData (family s (fun x => Boundary (I x)))
      (fun y => (F y.1).start (S y.1) (T y.1) (z y.1) (t y.1) (.inr y.2)) ∧
    PageData (family s (fun x => Boundary (I x)))
      (fun y => (F y.1).stop (S y.1) (T y.1) (z y.1) (.inr y.2)) := by
  let d := labels (fun x => RowEdge (I x))
  have b := Computes.outer s d
  have x := Clear.Writer.left (h.weaken d) (fun y => ord y.1) (fun y => S y.1) (fun y => T y.1)
    (a.lift Sigma.fst b) (w.lift Sigma.fst b) (fun y => l y.1) (fun y => m y.1) p.rowEdge
  have y := Clear.Writer.right (Ω:=Sigma (fun x => ColEdge (I x)))
    (I:=fun z => I z.1) (t:=fun z => t z.1) (fun z => S z.1) (fun z => T z.1) p.colEdge
  exact ⟨pages (A:=fun i => RowEdge (I i)) (B:=fun i => ColEdge (I i))
    (fun i k => (F i).start (S i) (T i) (z i) (t i) (.inr k)) x.start y.start,
    pages (A:=fun i => RowEdge (I i)) (B:=fun i => ColEdge (I i))
      (fun i k => (F i).stop (S i) (T i) (z i) (.inr k)) x.stop y.stop⟩

#print axioms edgeCosts
end TriangleTree.Book.Output
