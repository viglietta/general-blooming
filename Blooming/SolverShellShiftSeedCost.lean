import SolverShellShiftTally
import SolverShellShiftSpareRank

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerTree
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 300000
variable {Ω : Type} {s : Ω → Word} {q : Ω → ℕ} {H : Type}
  {A : Ω → Type} [∀ x, Fintype (A x)] [∀ x, SerialTag (A x)]
  {z : ∀ x, A x}

structure SeedData (s : Ω → Word) {q : Ω → ℕ} {H : Type} {A : Ω → Type}
    [∀ x, SerialTag (A x)] (e : ∀ x, Seed (q x) H ↪ A x) : Prop where
  bound : Count s q
  hub : ∀ i, Count s (fun x => SerialTag.tag (e x (.inl i)))
  ends : ∀ c : Bool, Count (Count.overFin s q)
    (fun y => SerialTag.tag (e y.1 (.inr (y.2,c))))

namespace SeedData
variable [Fintype H] {e : ∀ x, Seed (q x) H ↪ A x}

omit [∀ x, Fintype (A x)] in
theorem taken (u : SeedData s e) (v : Count s (fun x => SerialTag.tag (z x))) :
    Count s (fun x => SerialTag.taken (e x) (z x)) :=
  Count.seedSum (fun x i => if SerialTag.tag (e x i) < SerialTag.tag (z x) then 1 else 0)
    u.bound
    (fun i => Count.branch (Count.lt (u.hub i) v) (Count.const _ 1) (Count.const _ 0))
    (fun c => Count.branch (Count.lt (u.ends c) (v.weaken (Computes.num (n:=q))))
      (Count.const _ 1) (Count.const _ 0))

omit [∀ x, Fintype (A x)] in
theorem marked (u : SeedData s e) (v : Count s (fun x => SerialTag.tag (z x)))
    (f : ∀ x, Seed (q x) H → ℕ)
    (h : ∀ i, Count s (fun x => f x (.inl i)))
    (t : ∀ c : Bool, Count (Count.overFin s q) (fun y => f y.1 (.inr (y.2,c)))) :
    Count s (fun x => SerialTag.marked (e x) (f x) (z x)) :=
  Count.seedSum (fun x i =>
    if SerialTag.tag (e x i) = SerialTag.tag (z x) then f x i + 1 else 0)
    u.bound
    (fun i => Count.branch (Count.eq (u.hub i) v)
      (Count.add (h i) (Count.const _ 1)) (Count.const _ 0))
    (fun c => Count.branch (Count.eq (u.ends c) (v.weaken (Computes.num (n:=q))))
      (Count.add (t c) (Count.const _ 1)) (Count.const _ 0))

variable (cap : ∀ x, Fintype.card (A x) ≤ Fintype.card H + 4*q x)

theorem phaseCost (u : SeedData s e) (v : Count s (fun x => SerialTag.tag (z x)))
    (w : Count s (fun x => (SerialTag.rank (z x)).val)) (side : Bool) :
    Count s (fun x => DividerTree.phase (DividerTree.home (e x) side
      (SerialTag.middle (e x) (cap x)) (z x))) := by
  have it : Count (Count.overFin s q) (fun y => y.2.val) :=
    Computes.inner s (Computes.num (n:=q))
  have c := Count.const s
  have b := Count.const (Count.overFin s q)
  have f := u.marked (z:=z) v (fun _ => SerialTag.phaseTag side)
    (fun _ => c 0)
    (fun _ => Count.add (Count.add (Count.mul (b 2) it) (b 1)) (b side.toNat))
  have d := Count.half (Count.sub w (u.taken (z:=z) v))
  have a := Count.add (Count.add (Count.mul (c 2) d) (c 1)) (c side.toNat)
  exact (Count.branch (Count.isZero f (P:=fun x =>
    SerialTag.marked (e x) (SerialTag.phaseTag side) (z x) = 0) (fun _ => Iff.rfl))
      a (Count.sub f (c 1))).change fun x =>
    congrArg Bridge.Emit.ones (SerialTag.phase_read (e x) (cap x) side (z x)).symm

theorem posCost (u : SeedData s e) (v : Count s (fun x => SerialTag.tag (z x)))
    (w : Count s (fun x => (SerialTag.rank (z x)).val)) (hub : H → Bool) :
    Count s (fun x => DividerTree.rank (e x) (SerialTag.middle (e x) (cap x)) hub (z x)) := by
  have f := u.marked (z:=z) v (fun _ => SerialTag.posTag hub)
    (fun i => Count.const _ (extremity 2 (hub i)))
    (fun c => Count.const _ (extremity 2 c))
  have d := Count.parity (Count.sub w (u.taken (z:=z) v))
  exact (Count.branch (Count.isZero f (P:=fun x =>
    SerialTag.marked (e x) (SerialTag.posTag hub) (z x) = 0) (fun _ => Iff.rfl))
      (Count.add d (Count.const s 1)) (Count.sub f (Count.const s 1))).change fun x =>
    congrArg Bridge.Emit.ones (SerialTag.pos_read (e x) (cap x) hub (z x)).symm

#print axioms phaseCost
#print axioms posCost
end SeedData
end FreeNet.Distributed.Twelve.ShellScale.Code
