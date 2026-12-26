import SolverTriangularSerialContactCost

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

theorem padReader (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {q : ∀ x, Bits (I x)} {j : ∀ x, Rows (I x)}
    (a : Computes s (fun x => code (q x))) (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => contact (padded (I x)) (q x) (j x)) := by
  let A := fun x => E (I x)
  let B := fun x => V (I x)
  let D := fun x (r : Bits (I x)) =>
    Sum.elim (fun i => Sum.elim (fun k => contact (G (I x)) i k)
      (fun _ => none) (j x)) (fun _ => none) r
  suffices u : Reads s (fun x => D x (q x)) from
    u.change (fun x => (fromPad (G (I x)) _ _ (q x) (j x)).symm)
  apply Reads.sum (A:=A) (B:=fun x => Fin (extraE (I x))) (v:=q) a D _ (Reads.const _ none)
  let C := labels A
  let K := labels (fun y : Sigma A => B y.1)
  exact Reads.sum (A:=fun y : Sigma A => B y.1) (B:=fun y => Fin (extraV (I y.1)))
    (v:=fun y => j y.1) (b.weaken C)
    (fun y k => Sum.elim (fun l => contact (G (I y.1)) y.2 l) (fun _ => none) k)
    (relayReader ((h.weaken C).weaken K) (fun y => ord y.1.1)
      (q:=fun y => y.1.2) (j:=fun y => y.2)
      ((Computes.inner s C).weaken K) (Computes.inner _ K))
    (Reads.const _ none)

theorem markedCode (h : Computes s (fun x => NCLWord.encode (I x))) :
    Computes s (fun x => code (Twelve.marked (I x))) := by
  have u : Computes s (fun x => code (switch (I x))) := Computes.const s [false,true,true]
  have d := (uses h (i:=fun x => switch (I x)) u).card
  exact (Computes.const _ [false,false]).cat (u.pair d)

theorem selectorCode (s : Ω → Word) : Computes s (fun x => code (selector (I x))) :=
  Computes.const s (false :: false :: pairWords [] [])

theorem bitReader (h : Computes s (fun x => NCLWord.encode (I x)))
    {q : ∀ x, Bits (I x)} (a : Computes s (fun x => code (q x))) :
    Computes s (fun x => [init (I x) (q x)]) := by
  let A := fun x => E (I x)
  exact readSum (A:=A) (B:=fun x => Fin (extraE (I x))) (v:=q) a
    (fun x r => [init (I x) r])
    (original (h.weaken (labels A)) (i:=fun y => owner (net (I y.1)) y.2)
      (ownerCode (I:=fun y : Sigma A => I y.1) (v:=fun y => y.2) (Computes.inner s (labels A))))
    (Computes.const _ [true])

#print axioms padReader
#print axioms bitReader
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
