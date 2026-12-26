import SolverSampleRows
import SolverTriangularSerialWingSorted
import SolverShellShiftHalf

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

theorem upper_read {m : Ω → ℕ} {z : ∀ x, FanSample.Index (m x)}
    (v : Count s (fun x => (z x).val)) :
    Computes s (fun x => [upper (z x)]) :=
  Count.eq (Count.parity v) (Count.const s 1)

variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
include h ord

theorem rowSite_read (u : Computes s (fun x => Serial.code (i x)))
    {z : ∀ x, Fin (rowSize (i x))} (w : Count s (fun x => (z x).val)) :
    Computes s (fun x => Serial.code (rowSite (i x) (z x))) :=
  rowAddress h ord (i:=i) u (b:=fun x => (rowIndex (I x) (i x)).symm (z x))
    (w.change fun x => congrArg Emit.ones (congrArg Fin.val
      ((rowIndex (I x) (i x)).apply_symm_apply (z x))).symm)

theorem colSite_read (v : Computes s (fun x => Serial.code (j x)))
    {z : ∀ x, Fin (colSize (j x))} (w : Count s (fun x => (z x).val)) :
    Computes s (fun x => Serial.code (colSite (j x) (z x))) :=
  colAddress h ord (j:=j) v (a:=fun x => (colIndex (I x) (j x)).symm (z x))
    (w.change fun x => congrArg Emit.ones (congrArg Fin.val
      ((colIndex (I x) (j x)).apply_symm_apply (z x))).symm)

theorem rowNodes_read (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (a : Scalar s r) (c : Scalar s d) (u : Computes s (fun x => Serial.code (i x)))
    {z : ∀ x, FanSample.Index (rowSize (i x))} (w : Count s (fun x => (z x).val)) :
    VectorData s (fun x => rowNodes (S x) (d x) (i x) (z x)) :=
  rowPoint_read (i:=i) (j:=fun x => rowSite (i x) (cell (z x))) (b:=fun x => upper (z x)) h ord a c u
    (rowSite_read h ord (i:=i) u (z:=fun x => cell (z x)) (Count.half w))
    (upper_read (z:=z) w) S

theorem colNodes_read (S : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (a : Scalar s r) (c : Scalar s d) (v : Computes s (fun x => Serial.code (j x)))
    {z : ∀ x, FanSample.Index (colSize (j x))} (w : Count s (fun x => (z x).val)) :
    VectorData s (fun x => colNodes (S x) (d x) (j x) (z x)) :=
  colPoint_read (j:=j) (i:=fun x => colSite (j x) (cell (z x))) (b:=fun x => upper (z x)) h ord a c
    (colSite_read h ord (j:=j) v (z:=fun x => cell (z x)) (Count.half w)) v
    (upper_read (z:=z) w) S

#print axioms rowNodes_read
#print axioms colNodes_read

end TriangleTree.FanSample
