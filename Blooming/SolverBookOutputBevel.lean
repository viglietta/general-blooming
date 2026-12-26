import SolverBookOutputPinEnds
import SolverSampleLayoutBridge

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
open Clear.Order.Layout (combine bridge)

theorem combine_read {o u v : Ω → V} {f g : Ω → ℝ}
    (i : VectorData s o) (j : VectorData s u) (k : VectorData s v)
    (b : Scalar s f) (c : Scalar s g) :
    VectorData s (fun x => combine (o x) (u x) (v x) (f x) (g x)) :=
  ((i.scale b).plus (j.scale (((Scalar.one s).sub b).sub c))).plus (k.scale c)

theorem bridge_read {o u v : Ω → V} {g : Ω → ℝ}
    (i : VectorData s o) (j : VectorData s u) (k : VectorData s v) (c : Scalar s g) (b : Bool) :
    VectorData s (fun x => bridge (o x) (u x) (v x) (g x) b) := by
  have d := Scalar.numeral s 4
  have t := Scalar.numeral s 8
  cases b
  · exact combine_read i j k ((Scalar.one s).div d) (c.div d)
  exact combine_read i j k ((Scalar.one s).div t) (((Scalar.numeral s 3).mul c).div t)

include h ord a

theorem lastPin {b : ∀ x, A (I x) → Interval} (u : Intervals s (fun x => A (I x)) b)
    (v : ∀ x, PinsL (S x) (T x) (z x) (e x) (b x) (p x)) :
    VectorData s (fun x => SaddleKin.point (p x (2*Fintype.card (A (I x))-1))) := by
  have bnd (x : Ω) : 0 < Fintype.card (A (I x)) := long_chain (leftChain (K:=I x) (S x))
  let j := fun x => (⟨Fintype.card (A (I x))-1,by have := bnd x; omega⟩ :
    Fin (Fintype.card (A (I x))))
  have y := rowPair h ord a u v (k:=j) (Count.sub (Serial.board h).1.card (Count.const s 1))
  refine vector_eq y.2 ?_
  intro x
  apply congrArg SaddleKin.point
  apply congrArg (p x)
  have := bnd x
  dsimp only [j]
  omega

#print axioms lastPin
#print axioms bridge_read
end TriangleTree.Book.Output
