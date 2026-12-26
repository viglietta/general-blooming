import SolverBookSource
import SolverShellShiftEntry

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)

open Comparisons Comparisons.Pattern Comparisons.Wing

open ShellScale
variable {k : ℕ} (K : SingleCut.Instance k)

def radius := front (bound K)

theorem spaceL : Space (radius K) (Fintype.card (A K)) := front_space (dimensions K).1
theorem spaceR : Space (radius K) (Fintype.card (B K)) := front_space (dimensions K).2.1

def dyadicL := leftChain (K:=K) (spaceL K)
def dyadicR := rightChain (K:=K) (spaceR K)

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))

include h

theorem radius_read : Scalar s (fun x => radius (I x)) :=
  frontScale (I:=I) ((h.map Source.Wire.writer_poly).change fun x => Source.Wire.writer_spec (I x))

theorem tables (ord : ∀ x, Serial.Policy (I x)) :
    (∀ i : ∀ x, A (I x), Computes s (fun x => code (i x)) →
      RailData s (fun x => dyadicL (I x)) .left (fun x => radius (I x))
        (fun x => (orderL (I x) (i x)).val)) ∧
    (∀ j : ∀ x, B (I x), Computes s (fun x => code (j x)) →
      RailData s (fun x => dyadicR (I x)) .right (fun x => radius (I x))
        (fun x => (orderR (I x) (j x)).val)) :=
  ⟨fun i w => readL h ord (fun x => spaceL (I x)) (radius_read h) (i:=i) w,
   fun j w => readR h (fun x => spaceR (I x)) (radius_read h) (i:=j) w⟩

#print axioms tables
end TriangleTree.Book.Attach
