import SolverShellShiftSupportCost
import SolverShellShiftHingeOrdinal

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n k j : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ}
    {Z : ∀ x, Scheme (I x)} {l : ∀ x, Row (I x)} {m : ∀ x, Col (I x)}

theorem Slot.rowLayer (b : Slot s Z (fun x => .inl (l x))) :
    Count s (fun x => DividerSpine.index false ((Z x).D.mount (.inl (l x)))) := by
  apply (Count.half (Count.add b.phaseCost (Count.const s 1))).change
  intro x
  dsimp only
  rcases (Z x).D.left_chain (l x) with h|⟨i,h⟩
  · rw [h]
    apply congrArg Bridge.Emit.ones
    simp only [DividerSpine.index,DividerTree.phase]
  rw [h]
  apply congrArg Bridge.Emit.ones
  simp only [DividerSpine.index,DividerTree.phase,show false.toNat = 0 from rfl,ite_true]
  omega

theorem Slot.colLayer (b : Slot s Z (fun x => .inr (m x))) :
    Count s (fun x => DividerSpine.index true ((Z x).D.mount (.inr (m x)))) := by
  apply (Count.half b.phaseCost).change
  intro x
  dsimp only
  rcases (Z x).D.right_chain (m x) with h|⟨i,h⟩
  · rw [h]
    apply congrArg Bridge.Emit.ones
    simp only [DividerSpine.index,DividerTree.phase]
  rw [h]
  apply congrArg Bridge.Emit.ones
  simp only [DividerSpine.index,DividerTree.phase,show true.toNat = 1 from rfl,ite_true]
  omega

namespace AddressBook
variable (h : AddressBook s I) (ord : ∀ x, BlockOrder (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (a : Scalar s r)
include h

theorem rowStart (t : Count s k) :
    Count s (fun x => ((assigned ord x).rowCuts (S x)).startAt (k x)) :=
  Count.branch (Count.eq t (Count.const s 0)) (Count.const s 0)
    (Count.add (h.rowStop ord S (Count.sub t (Count.const s 1))) (Count.const s 1))

theorem colStart (t : Count s k) :
    Count s (fun x => ((assigned ord x).colCuts (S x)).startAt (k x)) :=
  Count.branch (Count.eq t (Count.const s 0)) (Count.const s 0)
    (Count.add (h.colStop ord S (Count.sub t (Count.const s 1))) (Count.const s 1))

theorem rowSeam (t : Count s k) :
    Count s (fun x => ((assigned ord x).rowCuts (S x)).seamIndex (k x)) :=
  Count.add (Count.add (Count.mul (Count.const s 2)
    (Count.sub (h.rowStop ord S t) (h.rowStart ord S t))) (Count.const s 1)) (Count.const s 1)

theorem colSeam (t : Count s k) :
    Count s (fun x => ((assigned ord x).colCuts (S x)).seamIndex (k x)) :=
  Count.add (Count.add (Count.mul (Count.const s 2)
    (Count.sub (h.colStop ord S t) (h.colStart ord S t))) (Count.const s 1)) (Count.const s 1)

include a

theorem rightBlock (t : Count s k) :
    Count s (fun x => (((assigned ord x).colCuts (S x)).block true (k x)).steps) :=
  ((h.rightChain S a).runTo true (h.colStart ord S t) (h.colStop ord S t)).length

theorem leftSpot (u : Count s k) (w : Count s j) :
    Count s (fun x => (assigned ord x).leftSpot (S x) (k x) (j x)) :=
  Count.branch (Count.eq u (Count.const s 0))
    (Count.add (Count.add (h.rightBlock ord S a (Count.const s 0)) (Count.const s 3)) w)
    (Count.add (Count.const s 1) w)

theorem rightSpot (u : Count s k) (w : Count s j) :
    Count s (fun x => (assigned ord x).rightSpot (S x) (k x) (j x)) :=
  Count.sub (Count.add (h.rightBlock ord S a u) (Count.const s 1)) w

#print axioms leftSpot
#print axioms rightSpot
end AddressBook
end FreeNet.Distributed.Twelve.ShellScale.Code
