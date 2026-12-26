import SolverShellShiftGuard
import SolverShellShiftEntry

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerTree
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r D : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}

structure Slot (s : Ω → Word) {I : ∀ x, SingleCut.Instance (n x)}
    (Z : ∀ x, Scheme (I x)) (b : ∀ x, Blade (I x)) : Prop where
  phaseCost : Count s (fun x => DividerTree.phase ((Z x).D.mount (b x)))
  posCost : Count s (fun x => (Z x).D.position (b x))

namespace Slot
variable {b : ∀ x, Blade (I x)}

theorem priority (a : Slot s Z b) :
    Count s (fun x => (Z x).priority (b x)) :=
  Count.add (Count.mul (Count.const s 4) a.phaseCost) a.posCost

variable (u : Slot s Z (fun x => .inl (l x))) (v : Slot s Z (fun x => .inr (k x)))
include u v

theorem guard :
    Computes s (fun x => [decide ((Z x).P.guard (l x) (k x))]) :=
  Count.isZero (P:=fun x => (Z x).P.guard (l x) (k x))
    (Count.penaltyCost u.phaseCost v.phaseCost u.posCost v.posCost)
    (fun x => (guard_iff (Z x) (l x) (k x)).trans (match_zero _ _ _ _))

theorem level :
    Count s (fun x => (Z x).level (l x) (k x)) :=
  Count.minimum u.phaseCost v.phaseCost

variable (S : ∀ x, Scale (I x) (r x) (D x))

theorem shift (a : Scalar s r) (d : Scalar s D) :
    Scalar s (fun x => ((Z x).board (S x)).shift (l x) (k x)) :=
  offset (Z:=Z) (l:=l) (k:=k) S a d (level u v) (guard u v)

theorem left (a : Scalar s r) (d : Scalar s D)
    (p : Count s (fun x => (Z x).rowNum (l x)))
    (q : Count s (fun x => (Z x).colNum (k x)))
    (lo : Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).lo))
    (hi : Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).hi)) :
    StripData s (r:=r) (fun x => ((Z x).board (S x)).leftStrip (l x)) k :=
  ⟨row (Z:=Z) (l:=l) S a p,Scalar.natural q,lo,hi,shift u v S a d⟩

theorem right (a : Scalar s r) (d : Scalar s D)
    (p : Count s (fun x => (Z x).rowNum (l x)))
    (q : Count s (fun x => (Z x).colNum (k x)))
    (lo : Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).lo))
    (hi : Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).hi)) :
    StripData s (r:=r) (fun x => ((Z x).board (S x)).rightStrip (k x)) l :=
  ⟨col (Z:=Z) (k:=k) S a q,Scalar.natural p,lo,hi,shift u v S a d⟩

#print axioms left
#print axioms right
end Slot
end FreeNet.Distributed.Twelve.ShellScale.Code
