import SolverWingCarry
import SolverBookWriterPoses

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

open Crossing (transport)

structure Both (s : Ω → Word)
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (t : Ω → ℝ) (κ : ∀ x, Key (I x)) (f : Ω → Face) : Prop where
  start : PageData s (fun x => transport
    (ambient (S x) (T x) (Front.dial (r x) (home (I x))) (first (S x) (T x) (t x))
        (κ x)) (f x))
  stop : PageData s (fun x => transport
    (ambient (S x) (T x) (finish (S x) (T x)) Real.pi (κ x)) (f x))

variable {f : Ω → Face} {κ : ∀ x, Key (I x)}

theorem both (p : PageData s f)
    (a : ∀ {P : Ω → V}, VectorData s P → Poses (I:=I) s S T t κ P) :
    Both (I:=I) s S T t κ f :=
  ⟨⟨(a p.apex).start,(a p.lo).start,(a p.hi).start⟩,
    ⟨(a p.apex).stop,(a p.lo).stop,(a p.hi).stop⟩⟩

variable (w : Scalar s t) (g : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140) (p : PageData s f)

include p

theorem right : Both (I:=I) s S T t (fun _ => .inr none) f :=
  both (I:=I) S T p (fun z => rightPage (I:=I) S T z)

include h ord a
include v in
theorem rightBlade : Both (I:=I) s S T t (fun x => .inr (some (j x))) f :=
  both (I:=I) S T p (fun z => colPage h ord S T a (j:=j) v z)

include w g m
theorem left : Both (I:=I) s S T t (fun _ => .inl none) f :=
  both (I:=I) S T p (fun z => leftPage h ord S T a w g m z)

include u in
theorem leftBlade : Both (I:=I) s S T t (fun x => .inl (some (i x))) f :=
  both (I:=I) S T p (fun z => rowPage h ord S T a (i:=i) u w g m z)

#print axioms rightBlade
#print axioms leftBlade
end TriangleTree.Book.Clear.Writer
