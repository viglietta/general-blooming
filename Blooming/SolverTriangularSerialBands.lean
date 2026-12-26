import SolverTriangularSerialCells
import SolverShellShiftBlade

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

open Bridge
open Source.Marked (Edges Gates net)
open ForkRelay (owner Uses Link slot)
open ForkTransfer (E V G)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

open BitGrid Physical

theorem Reads.scalar {f : Ω → ℝ} (h : Reads s f)
    {k : ℕ} (b : ∀ x, Height k (f x)) : Scalar s f := by
  let w : ℝ → Formula := fun z => if e : Height k z then Classical.choose (Enc.lit_aux e)
    else Classical.choose (Enc.lit_aux Height.zero)
  refine ⟨fun x => w (f x),h (fun z => (w z).code),?_⟩
  intro x
  dsimp only [w]
  rw [dite_eq_left (b x)]
  exact (Classical.choose_spec (Enc.lit_aux (b x))).1

variable {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}

theorem fstEndpoints (h : Reads s (fun x => entry (I x) (l x) (k x))) :
    Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).lo) ∧
    Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).hi) := by
  have t (x) := (Rational.band_cost (padded (I x)) (selector (I x)) (Twelve.marked (I x))
    (l x) (k x)).1
  exact ⟨(h.map (fun d => (fstBand d).lo)).scalar (k:=4) (fun x => (t x).1),
    (h.map (fun d => (fstBand d).hi)).scalar (k:=4) (fun x => (t x).2)⟩

theorem sndEndpoints (h : Reads s (fun x => entry (I x) (l x) (k x))) :
    Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).lo) ∧
    Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).hi) := by
  have t (x) := (Rational.band_cost (padded (I x)) (selector (I x)) (Twelve.marked (I x))
    (l x) (k x)).2
  exact ⟨(h.map (fun d => (sndBand d).lo)).scalar (k:=4) (fun x => (t x).1),
    (h.map (fun d => (sndBand d).hi)).scalar (k:=4) (fun x => (t x).2)⟩

#print axioms fstEndpoints
#print axioms sndEndpoints
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
