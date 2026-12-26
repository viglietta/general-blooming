import SolverBookGlide
import SolverSampleChartRead
import SolverShellShiftPose
import SolverTriangularSerialHome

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

include h a

include ord in
theorem leftFoot : VectorData s (fun x => footL (I x) (S x)) :=
  (rows_read h ord).endpoint S (z:=fun _ => Side.left.base 1)
    (fun _ => sign .left) a (sign_read s .left) (Serial.board h).1.card .left

theorem rightFoot : VectorData s (fun x => footR (I x) (T x)) :=
  (cols_read h).endpoint T (z:=fun _ => Side.right.base 1)
    (fun _ => sign .right) a (sign_read s .right) (Serial.board h).2.1.card .right

include ord u in
theorem row :
    ShellScale.Code.RailData s (r:=r)
      (fun x => bar (rows (I x)) (S x) .left (orderL (I x) (i x)).isLt 1 le_rfl (by norm_num)) := by
  have z := Attach.readL h ord S a (i:=i) u
  exact ⟨a,sign_read s .left,center_read (orderL_read h (i:=i) u),z.offset,z.rate,Scalar.one s⟩

include v in
theorem col :
    ShellScale.Code.RailData s (r:=r)
      (fun x => bar (cols (I x)) (T x) .right (orderR (I x) (j x)).isLt 1 le_rfl (by norm_num)) := by
  have z := Attach.readR h T a (i:=j) v
  exact ⟨a,sign_read s .right,center_read (orderR_read h (i:=j) v),z.offset,z.rate,Scalar.one s⟩

include u in
theorem dialL : Scalar s (fun x => Front.dial (r x) (home (I x)) (.inl (i x))) :=
  ((a.pow 27).mul (Serial.homeL h (l:=i) u)).div (Scalar.numeral s 2)

include ord v in
theorem dialR : Scalar s (fun x => Front.dial (r x) (home (I x)) (.inr (j x))) :=
  ((a.pow 27).mul (Serial.homeR h ord (k:=j) v)).div (Scalar.numeral s 2)

#print axioms row
#print axioms col
#print axioms dialL
#print axioms dialR
end TriangleTree.Book.Clear.Writer
