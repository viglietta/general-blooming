import SolverBookOutputRank
import SolverBookOutputClips
import SolverBookOutputZip
import SolverSampleLayoutPins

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

include h a

include ord in
theorem rowPair {b : ∀ x, A (I x) → Interval} (u : Intervals s (fun x => A (I x)) b)
    (v : ∀ x, PinsL (S x) (T x) (z x) (e x) (b x) (p x))
    {k : ∀ x, Fin (Fintype.card (A (I x)))} (j : Count s (fun x => (k x).val)) :
    VectorData s (fun x => SaddleKin.point (p x (2*(k x).val))) ∧
    VectorData s (fun x => SaddleKin.point (p x (2*(k x).val+1))) := by
  let i := fun x => (orderL (I x)).symm (k x)
  have f (x : Ω) : orderL (I x) (i x) = k x := Equiv.apply_symm_apply _ _
  have w : Count s (fun x => (orderL (I x) (i x)).val) :=
    j.change fun x => congrArg Emit.ones (congrArg Fin.val (f x).symm)
  have d := rowCode h (i:=i) w
  have g := Attach.readL h ord S a (i:=i) d
  let m := fun x => (⟨x,i x⟩ : Sigma (fun x => A (I x)))
  have y := (Computes.source s).pair d
  constructor
  · refine vector_eq (Clear.Writer.trim_read g.near g.far (u.lower.lift m y)) ?_
    intro x
    rw [← f x,(v x).near]
    rfl
  refine vector_eq (Clear.Writer.trim_read g.near g.far (u.upper.lift m y)) ?_
  intro x
  rw [← f x,(v x).far]
  rfl

theorem colPair {b : ∀ x, B (I x) → Interval} (u : Intervals s (fun x => B (I x)) b)
    (v : ∀ x, PinsR (S x) (T x) (z x) (e x) (b x) (p x))
    {k : ∀ x, Fin (Fintype.card (B (I x)))} (j : Count s (fun x => (k x).val)) :
    VectorData s (fun x => SaddleKin.point (p x (2*(k x).val))) ∧
    VectorData s (fun x => SaddleKin.point (p x (2*(k x).val+1))) := by
  let i := fun x => (orderR (I x)).symm (k x)
  have f (x : Ω) : orderR (I x) (i x) = k x := Equiv.apply_symm_apply _ _
  have w : Count s (fun x => (orderR (I x) (i x)).val) :=
    j.change fun x => congrArg Emit.ones (congrArg Fin.val (f x).symm)
  have d := colCode h (i:=i) w
  have g := Attach.readR h T a (i:=i) d
  let m := fun x => (⟨x,i x⟩ : Sigma (fun x => B (I x)))
  have y := (Computes.source s).pair d
  constructor
  · refine vector_eq (Clear.Writer.trim_read g.far g.near (u.upper.lift m y)) ?_
    intro x
    rw [← f x,(v x).near]
    rfl
  refine vector_eq (Clear.Writer.trim_read g.far g.near (u.lower.lift m y)) ?_
  intro x
  rw [← f x,(v x).far]
  rfl

#print axioms rowPair
#print axioms colPair
end TriangleTree.Book.Output
