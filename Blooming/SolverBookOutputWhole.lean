import SolverBookOutputClosure
import SolverBookOutputBevel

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

open Clear.Order.Layout (PinsL PinsR)
open FanSample.Clip (Interval)
open SaddleKin (V coords)
open FanSample.Deck (Pt)
variable {r δ : Ω → ℝ} {S : ∀ x, Space (r x) (Fintype.card (A (I x)))}
    {T : ∀ x, Space (r x) (Fintype.card (B (I x)))}
    {z : ∀ x, |δ x| ≤ 3} {e : Ω → Interval} {p : Ω → ℕ → Pt}
    (a : Scalar s r)
variable {F : ∀ x, CutBook (I x)}
include h ord a

private theorem bridge_cost
    (q : Scalar s (fun x => (e x).l)) (j : Bool) :
    VectorData s (fun x => Clear.Order.Layout.bridge
      (rim (I x) (S x) (T x) (e x).l) (footL (I x) (S x)) (topR (I x) (T x))
      (bevelScale (footL (I x) (S x)) (footR (I x) (T x)) (topR (I x) (T x)) (e x).l) j) := by
  have A₀ := Clear.Writer.leftFoot h ord S a
  have B₀ := Clear.Writer.rightTop h T a
  have C₀ := Clear.Writer.rightFoot h T a
  have d := A₀.minus C₀
  have v := (q.mul (d.inner d)).div (d.inner (A₀.minus B₀))
  exact bridge_read (Clear.Writer.rim_read h ord S T a q) A₀ B₀ v j

omit h ord a in
private theorem as_point {t : Ω → V} {m : Ω → Pt}
    (v : VectorData s t) (a : ∀ x, m x = coords (t x)) :
    VectorData s (fun x => SaddleKin.point (m x)) := by
  have k : (fun x => SaddleKin.point (m x)) = t := by
    funext x
    rw [a]
    rfl
  rw [k]
  exact v

theorem inventory
    (b : Intervals s (fun x => A (I x)) (fun x => (F x).rows))
    (c : Intervals s (fun x => B (I x)) (fun x => (F x).cols))
    (q : Scalar s (fun x => (e x).l)) (g : Scalar s (fun x => (e x).u))
    (P : ∀ x, Closure (F x) (S x) (T x) (z x) (e x)) :
    Inventory s I F := by
  have A₀ := Clear.Writer.leftFoot h ord S a
  have C₀ := Clear.Writer.rightFoot h T a
  have t := Clear.Writer.rim_read h ord S T a q
  have m := lastPin (S:=S) (T:=T) (z:=z) (e:=e) (p:=fun x => (F x).left) h ord a b (fun x => (P x).rows)
  have y := Clear.Writer.trim_read m t ((Scalar.one s).div (Scalar.numeral s 2))
  have u := Clear.Writer.trim_read y A₀ ((Scalar.one s).div (Scalar.numeral s 4))
  have k := Clear.Writer.trim_read C₀ (Clear.Writer.leftTop h ord S a) q
  refine finalMarks (F:=F) (S:=S) (T:=T) (z:=z) (e:=e) h ord a q g (fun x => (P x).rows) (fun x => (P x).cols)
    b c ?_ ?_ ?_ ?_
  · exact as_point u (fun x => (P x).bevel)
  · exact as_point k (fun x => (P x).last)
  · exact as_point (bridge_cost (S:=S) (T:=T) (e:=e) h ord a q false) (fun x => (P x).inside)
  exact as_point (bridge_cost (S:=S) (T:=T) (e:=e) h ord a q true) (fun x => (P x).outside)

#print axioms inventory
end TriangleTree.Book.Output
