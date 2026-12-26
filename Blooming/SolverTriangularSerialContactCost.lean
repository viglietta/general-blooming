import SolverTriangularSerialContact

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

theorem Reads.test {U : Type} {f g : Ω → U} {p : Ω → Prop}
    (h : Computes s (fun x => [decide (p x)])) (a : Reads s f) (b : Reads s g) :
    Reads s (fun x => if p x then f x else g x) :=
  Reads.cond h a b

theorem gateReader (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {q : ∀ x, E (I x)} {j : ∀ x, Gates (I x)}
    (a : Computes s (fun x => code (q x))) (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => contact (G (I x)) (q x) (.inl (j x))) := by
  let i := fun x => owner (net (I x)) (q x)
  have u := ownerCode (I:=I) (v:=q) a
  have t := copyCode h ord (i:=i) (j:=j) u b
  have c := (relay h).1.same (i:=q) (j:=fun x => ForkRelay.read (net (I x)) (j x) (i x)) a t
  apply (Reads.test c (contacts h (i:=i) u (j:=j) b) (Reads.const _ none)).change
  intro x
  change _ = contact (ForkRelay.net (net (I x))) (q x) (.inl (j x))
  simp only [fromGate,i]
  split_ifs <;> rfl

theorem linkReader (h : Computes s (fun x => NCLWord.encode (I x)))
    {q : ∀ x, E (I x)} {l : ∀ x, Link (net (I x))}
    (a : Computes s (fun x => code (q x))) (b : Computes s (fun x => code (l x))) :
    Reads s (fun x => contact (G (I x)) (q x) (.inr (l x))) := by
  have p : Computes s (fun x => pairWords (code (l x).1) (ones (l x).2.val)) := b
  have d := (uses h (i:=fun x => (l x).1) p.fst).card
  have u := Count.add (n:=fun x => (l x).2.val) p.snd (Count.const s 1)
  have e := Count.isZero (P:=fun x => ForkRelay.early (net (I x)) (l x))
    (Count.sub u d) (fun _ => Nat.sub_eq_zero_iff_le.symm)
  have c := (relay h).1
  have t := c.same (i:=q) (j:=fun x => ForkRelay.next (net (I x)) (l x)) a
    ((Computes.const s [false]).cat (p.fst.pair u))
  have r := c.same (i:=q) (j:=fun x => ForkRelay.prev (net (I x)) (l x)) a
    ((Computes.const s [false]).cat p)
  have m := c.same (i:=q) (j:=fun x => .inr (l x)) a ((Computes.const s [true]).cat b)
  have lo (w : Bool) := Reads.const s (some (w,bothLo))
  have hi (w : Bool) := Reads.const s (some (w,bothHi))
  have z := Reads.const s (none : SignedBand)
  apply (Reads.cond e
    (Reads.test t (lo true) (Reads.test r (hi false) (Reads.test m (hi false) z)))
    (Reads.test r (lo false) (Reads.test t (hi true) (Reads.test m (hi true) z)))).change
  intro x
  change _ = contact (ForkRelay.net (net (I x))) (q x) (.inr (l x))
  simp only [fromLink]
  split_ifs <;> rfl

theorem relayReader (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {q : ∀ x, E (I x)} {j : ∀ x, V (I x)}
    (a : Computes s (fun x => code (q x))) (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => contact (G (I x)) (q x) (j x)) := by
  let A := labels (fun x => Gates (I x))
  let B := labels (fun x => Link (net (I x)))
  exact Reads.sum (A:=fun x => Gates (I x)) (B:=fun x => Link (net (I x))) (v:=j) b
    (fun x k => contact (G (I x)) (q x) k)
    (gateReader (h.weaken A) (fun y => ord y.1) (q:=fun y => q y.1) (j:=fun y => y.2)
      (a.weaken A) (Computes.inner s A))
    (linkReader (h.weaken B) (q:=fun y => q y.1) (l:=fun y => y.2)
      (a.weaken B) (Computes.inner s B))

#print axioms relayReader
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
