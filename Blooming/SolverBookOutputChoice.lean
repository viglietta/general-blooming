import SolverBookOutputWhole
import SolverBookOutputFinished
import SolverBookOutputCut
import SolverSampleLayoutBuild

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

open Clear.Order.Layout (build realized cutSpine clipL clipR row_bounds col_bounds spine_bounds)
variable {r δ t : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)
    (w : Scalar s t) (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140)

include h ord a z in

theorem supply : Inventory s I (fun x => build (I x) (S x) (T x)) := by
  refine inventory (F:=fun x => build (I x) (S x) (T x)) (S:=S) (T:=T) (z:=z) (e:=fun x => cutSpine (S x).toSmall)
    h ord a ?_ ?_ (a.pow 200) ((Scalar.one _).sub (a.pow 200)) ?_
  · exact chosen_rows h S a
  · exact chosen_cols h T a
  exact fun x => realized (I x) (S x) (T x) (z x)

def builtPlan (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (a : Scalar s r) (c : Scalar s δ) (w : Scalar s t)
    (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140) :
    Plan s (fun x => Tag (I x))
      (fun x => (build (I x) (S x) (T x)).start (S x) (T x) (z x) (t x))
      (fun x => (build (I x) (S x) (T x)).stop (S x) (T x) (z x)) :=
  assemble S T z h ord a c w l m (supply h ord S T z a)

#print axioms supply
#print axioms builtPlan
end TriangleTree.Book.Output
