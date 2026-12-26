import SolverBookOutputPinMarks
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

open Clear.Order.Layout (PinsL PinsR)
open FanSample.Clip (Interval)
open SaddleKin (V coords)
open FanSample.Deck (Pt)
variable {r δ : Ω → ℝ} {S : ∀ x, Space (r x) (Fintype.card (A (I x)))}
    {T : ∀ x, Space (r x) (Fintype.card (B (I x)))}
    {z : ∀ x, |δ x| ≤ 3} {e : Ω → Interval} {p : Ω → ℕ → Pt}
    (a : Scalar s r)
open CutBook
variable {F : ∀ x, CutBook (I x)}
    (q : Scalar s (fun x => (e x).l)) (g : Scalar s (fun x => (e x).u))
    (l : ∀ x, PinsL (S x) (T x) (z x) (e x) (F x).rows (F x).left)
    (v : ∀ x, PinsR (S x) (T x) (z x) (e x) (F x).cols (F x).right)

include h ord a q g l v

theorem finalMarks
    (b : Intervals s (fun x => A (I x)) (fun x => (F x).rows))
    (c : Intervals s (fun x => B (I x)) (fun x => (F x).cols))
    (p : VectorData s (fun x => SaddleKin.point ((F x).left (2*Fintype.card (A (I x))))))
    (j : VectorData s (fun x => SaddleKin.point ((F x).left (2*Fintype.card (A (I x))+3))))
    (y : VectorData s (fun x => SaddleKin.point ((F x).right (2*Fintype.card (B (I x))+2))))
    (w : VectorData s (fun x => SaddleKin.point ((F x).right (2*Fintype.card (B (I x))+3)))) :
    Inventory s I F := by
  have k := Clear.Writer.rim_read h ord S T a q
  have t := Clear.Writer.rim_read h ord S T a g
  refine ⟨b,c,rowMarks h ord a b l ?_,colMarks h a c v ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact p
    · exact vector_eq k (fun x => congrArg SaddleKin.point (l x).own.symm)
    · exact vector_eq t (fun x => congrArg SaddleKin.point (l x).opp.symm)
    exact j
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact vector_eq t (fun x => congrArg SaddleKin.point (v x).own.symm)
  · exact vector_eq k (fun x => congrArg SaddleKin.point (v x).opp.symm)
  · exact y
  exact w

#print axioms finalMarks
end TriangleTree.Book.Output
