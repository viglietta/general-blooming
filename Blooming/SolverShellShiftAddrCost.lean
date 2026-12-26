import SolverShellShiftEndpointTags
import SolverShellShiftSeedCost
import SolverShellShiftTagCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerTree Schedule
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n m j : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem Count.address (base : ℕ) (c : Bool) (a : Count s n) (b : Count s m) (t : Count s j) :
    Count s (fun x => Schedule.address base (n x) (m x) (j x) c) := by
  have k := Count.const s
  have y := Count.add (Count.mul (k 2) (Count.sub t b)) (k c.toNat)
  have z := Count.pairNat (Count.add a t) (k c.toNat)
  exact Count.branch (Count.lt t b)
    (Count.add (k base) (Count.add (Count.mul (k 2) z) (k 1)))
    (Count.add (k base) (Count.mul (k 2) (Count.add (Count.mul (k 2) y) (k 1))))

theorem Count.groupCount (a : Count s (fun x => Fintype.card (Bits (I x)))) :
    Count s (fun x => groups (I x)) := by
  have t := Count.half (Count.half a)
  exact (Count.add (Count.mul (Count.const s 5) t) (Count.const s 16)).change fun x =>
    congrArg ones (show 5*(Fintype.card (Bits (I x))/2/2)+16 = groups (I x) by
      rw [card_bits]; unfold groups budget; omega)

variable (ord : ∀ x, BlockOrder (I x))

abbrev assigned := fun x => Schedule.fixed (I x) (ord x).sorted
abbrev leftKeys := fun x => leftSeed (assigned ord x).P .s (freeHub (I x))
abbrev rightKeys := fun x => rightSeed (assigned ord x).P

theorem leftSeedCost (a : Count s (fun x => Fintype.card (Bits (I x)))) :
    SeedData s (leftKeys ord) := by
  let q : Ω → ℕ := fun x => groups (I x)
  have b := Count.groupCount (I:=I) a
  refine ⟨b,fun _ => Count.const s 0,fun c => ?_⟩
  have u : Count (Count.overFin s q) (fun y => y.2.val) :=
    Computes.inner s (Computes.num (n:=q))
  have d := Count.address 5 c (Count.const _ 0) (a.weaken (Computes.num (n:=q))) u
  exact d.change fun y => congrArg ones ((ord y.1).left_tag y.2 c).symm

theorem rightSeedCost (a : Count s (fun x => Fintype.card (Bits (I x)))) :
    SeedData s (rightKeys ord) := by
  let q : Ω → ℕ := fun x => groups (I x)
  have b := Count.groupCount (I:=I) a
  have r : Count s (fun x => Fintype.card (Rows (I x))) :=
    (Count.add a (Count.const s 20)).change fun x => by simp only [card_rows,card_bits]
  refine ⟨b,fun c => ?_,fun c => ?_⟩
  · have d := Count.address 3 c a r (Count.const s 0)
    exact d.change fun x => congrArg ones ((ord x).right_tag 0 c).symm
  · have u : Count (Count.overFin s q) (fun y => y.2.val) :=
      Computes.inner s (Computes.num (n:=q))
    have d := Count.address 3 c (a.weaken (Computes.num (n:=q)))
      (r.weaken (Computes.num (n:=q))) (Count.add u (Count.const _ 1))
    exact d.change fun y => congrArg ones ((ord y.1).right_tag y.2.succ c).symm

#print axioms leftSeedCost
#print axioms rightSeedCost
end FreeNet.Distributed.Twelve.ShellScale.Code
