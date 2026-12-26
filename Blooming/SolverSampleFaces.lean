import SolverSampleCharts
import SolverSampleCorners
import SolverSampleWriter

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r d : Ω → ℝ} {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
  (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
  (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
  (z : ∀ x, |d x| ≤ 3) (a : Scalar s r) (c : Scalar s d)
include h ord a c

theorem rowChart_read (u : Computes s (fun x => Serial.code (i x))) :
    ChartData s (fun x => rowChart (S x) (T x) (z x) (i x)) := by
  have p := Book.Attach.readL h ord S a (i:=i) u
  exact ⟨p.near,p.far,fun k w => rowNodes_read h ord S a c (i:=i) u
    (z:=fun x => Fin.cast (rowLen (i x)) (k x)) w⟩

theorem colChart_read (v : Computes s (fun x => Serial.code (j x))) :
    ChartData s (fun x => colChart (S x) (T x) (z x) (j x)) := by
  have p := Book.Attach.readR h T a (i:=j) v
  exact ⟨p.far,p.near,fun k w => colNodes_read h ord T a c (j:=j) v
    (z:=fun x => Fin.cast (colLen (j x)) (k x)) w⟩

theorem rowFace_read (u : Computes s (fun x => Serial.code (i x)))
    {k : ∀ x, Fin (rowTurns (i x) + 1)} (w : Count s (fun x => (k x).val)) :
    PageData s (fun x => (rowChart (S x) (T x) (z x) (i x)).chain.face (k x)) :=
  (rowChart_read h ord S T z a c (i:=i) u).face (i:=k) w

theorem colFace_read (v : Computes s (fun x => Serial.code (j x)))
    {k : ∀ x, Fin (colTurns (j x) + 1)} (w : Count s (fun x => (k x).val)) :
    PageData s (fun x => (colChart (S x) (T x) (z x) (j x)).chain.face (k x)) :=
  (colChart_read h ord S T z a c (j:=j) v).face (i:=k) w

#print axioms rowFace_read
#print axioms colFace_read

end TriangleTree.FanSample
