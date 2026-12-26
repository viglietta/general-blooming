import SolverBookOutputPins
import SolverBookWriterCovers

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

theorem Intervals.lift {U : Ω → Type} [∀ x, Layout (U x)] {b : ∀ x, U x → Interval}
    (u : Intervals s U b) {Y : Type} {v : Y → Word} (f : Y → Ω)
    (e : Computes v (fun y => s (f y))) :
    Intervals v (fun y => U (f y)) (fun y => b (f y)) := by
  let d := labels (fun y => U (f y))
  let q := fun j : Sigma (fun y => U (f y)) => (⟨f j.1,j.2⟩ : Sigma U)
  have w := (e.weaken d).pair (Computes.inner v d)
  exact ⟨u.lower.lift q w,u.upper.lift q w⟩

include h a
include ord in
theorem rowMarks {b : ∀ x, A (I x) → Interval} (u : Intervals s (fun x => A (I x)) b)
    (v : ∀ x, PinsL (S x) (T x) (z x) (e x) (b x) (p x))
    (d : ∀ i : Fin 4, VectorData s
      (fun x => SaddleKin.point (p x (2*Fintype.card (A (I x))+i.val)))) :
    Marks s (fun x => Fintype.card (A (I x))) p := by
  let q := labels (fun x => Fin (Fintype.card (A (I x))))
  have y := Computes.outer s q
  have g := u.lift Sigma.fst y
  have t := rowPair (h.weaken q) (fun j => ord j.1) (a.lift Sigma.fst y)
    g (fun j => v j.1) (k:=fun j => j.2) (Computes.inner s q)
  exact Interleaved.marks ⟨(Serial.board h).1.card,
    fun x => long_chain (leftChain (K:=I x) (S x)),t.1,t.2,d⟩

theorem colMarks {b : ∀ x, B (I x) → Interval} (u : Intervals s (fun x => B (I x)) b)
    (v : ∀ x, PinsR (S x) (T x) (z x) (e x) (b x) (p x))
    (d : ∀ i : Fin 4, VectorData s
      (fun x => SaddleKin.point (p x (2*Fintype.card (B (I x))+i.val)))) :
    Marks s (fun x => Fintype.card (B (I x))) p := by
  let q := labels (fun x => Fin (Fintype.card (B (I x))))
  have y := Computes.outer s q
  have g := u.lift Sigma.fst y
  have t := colPair (h.weaken q) (a.lift Sigma.fst y)
    g (fun j => v j.1) (k:=fun j => j.2) (Computes.inner s q)
  exact Interleaved.marks ⟨(Serial.board h).2.1.card,
    fun x => long_chain (rightChain (K:=I x) (T x)),t.1,t.2,d⟩

#print axioms rowMarks
#print axioms colMarks
end TriangleTree.Book.Output
