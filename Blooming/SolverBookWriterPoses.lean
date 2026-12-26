import SolverBookWriterSpine
import SolverBookWriterBlades
import SolverBookLaunch
import SolverBookAssigned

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

structure Poses (s : Ω → Word)
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (t : Ω → ℝ) (κ : ∀ x, Key (I x)) (P : Ω → V) : Prop where
  start : VectorData s (fun x => SaddleKin.point
    ((ambient (S x) (T x) (Front.dial (r x) (home (I x))) (first (S x) (T x) (t x))
        (κ x)).f (coords (P x))))
  stop : VectorData s (fun x => SaddleKin.point
    ((ambient (S x) (T x) (finish (S x) (T x)) Real.pi (κ x)).f (coords (P x))))

variable (w : Scalar s t) (g : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140) (p : VectorData s P)

include p
theorem rightPage : Poses (I:=I) s S T t (fun _ => .inr none) P :=
  ⟨p,p⟩

include h ord a
include v in
theorem colPage : Poses (I:=I) s S T t (fun x => .inr (some (j x))) P :=
  ⟨colStart h ord T a (j:=j) v p,colEnd h T a (j:=j) v p⟩

include w g m
theorem leftPage : Poses (I:=I) s S T t (fun _ => .inl none) P :=
  ⟨spineStart h ord S T a w g m p,spineEnd h ord S T a p⟩

include u in
theorem rowPage : Poses (I:=I) s S T t (fun x => .inl (some (i x))) P :=
  ⟨spineStart h ord S T a w g m (rowStart h ord S a (i:=i) u p),
    spineEnd h ord S T a (rowEnd h ord S a (i:=i) u p)⟩

#print axioms rightPage
#print axioms leftPage
#print axioms rowPage
#print axioms colPage
end TriangleTree.Book.Clear.Writer
