import SolverSampleFaces
import SolverSampleClipSides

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

open FanSample.Clip (Interval)

theorem trim_read {Q : Ω → V} (p : VectorData s P) (q : VectorData s Q) (k : Scalar s t) :
    VectorData s (fun x => trim (P x) (Q x) (t x)) :=
  (p.scale ((Scalar.one s).sub k)).plus (q.scale k)

variable {b : Ω → Interval} (l : Scalar s (fun x => (b x).l)) (y : Scalar s (fun x => (b x).u))

include l y

theorem clipped_read {m : Ω → ℕ} {F : ∀ x, Chart (m x)} (w : ChartData s F)
    (z : ∀ x, cyclic (F x).side (F x).corners) :
    ChartData s (fun x => Clip.blade (F x) (b x) (z x)) :=
  ⟨trim_read w.apex w.pivot l,trim_read w.apex w.pivot y,w.sample⟩

variable {d : Ω → ℝ} (z : ∀ x, |d x| ≤ 3) (c : Scalar s d)

include h ord a c
include u in
theorem rowTrim_read {k : ∀ x, Fin (rowTurns (i x)+1)} (q : Count s (fun x => (k x).val)) :
    PageData s (fun x => (rowTrim (S x) (T x) (z x) (i x) (b x)).chain.face (k x)) :=
  (clipped_read (b:=b) l y (rowChart_read h ord S T z a c (i:=i) u)
    (fun x => rowCycle (S x) (T x) (z x) (i x))).face (i:=k) q

include v in
theorem colTrim_read {k : ∀ x, Fin (colTurns (j x)+1)} (q : Count s (fun x => (k x).val)) :
    PageData s (fun x => (colTrim (S x) (T x) (z x) (j x) (b x)).chain.face (k x)) :=
  (clipped_read (b:=b) l y (colChart_read h ord S T z a c (j:=j) v)
    (fun x => colCycle (S x) (T x) (z x) (j x))).face (i:=k) q

#print axioms rowTrim_read
#print axioms colTrim_read
end TriangleTree.Book.Clear.Writer
