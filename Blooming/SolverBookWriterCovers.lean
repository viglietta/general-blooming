import SolverBookWriterTrim
import SolverBookWriterBar
import SolverBookShut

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

variable {l y : Ω → ℝ} (b : Scalar s l) (k : Scalar s y)

include h a

include ord in
theorem leftTop : VectorData s (fun x => topL (I x) (S x)) :=
  (rows_read h ord).endpoint S (z:=fun _ => Side.left.base 1)
    (fun _ => sign .left) a (sign_read s .left) (Count.const s 0) .left

theorem rightTop : VectorData s (fun x => topR (I x) (T x)) :=
  (cols_read h).endpoint T (z:=fun _ => Side.right.base 1)
    (fun _ => sign .right) a (sign_read s .right) (Count.const s 0) .right

include ord b

theorem rim_read : VectorData s (fun x => rim (I x) (S x) (T x) (l x)) :=
  trim_read (leftFoot h ord S a) (rightFoot h T a) b

include k

theorem leftCover :
    PageData s (fun x => coverL (I x) (S x) (T x) (l x) (y x)) :=
  ⟨leftTop h ord S a,rim_read h ord S T a b,rim_read h ord S T a k⟩

theorem rightCover :
    PageData s (fun x => coverR (I x) (S x) (T x) (l x) (y x)) :=
  ⟨rightTop h T a,rim_read h ord S T a b,rim_read h ord S T a k⟩

#print axioms leftCover
#print axioms rightCover
end TriangleTree.Book.Clear.Writer
