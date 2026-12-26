import SolverTriangularSerialReads
import SolverTriangularSerialBoard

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

abbrev Stage {m : ℕ} (K : SingleCut.Instance m) :=
  Index (Bits K) (Rows K) × Bool

variable {U : Type}

theorem leftCases {i : ∀ x, Row (I x)} (a : Computes s (fun x => code (i x)))
    (f : ∀ x, Row (I x) → U)
    (p : ∀ {Y : Type} {u : Y → Word} (r : Y → Ω), Computes u (fun y => s (r y)) →
      ∀ v : ∀ y, Bits (I (r y)), Computes u (fun y => code (v y)) →
        Reads u (fun y => f (r y) (.x (.inl (v y)))))
    (q : ∀ {Y : Type} {u : Y → Word} (r : Y → Ω), Computes u (fun y => s (r y)) →
      ∀ v : ∀ y, Stage (I (r y)), Computes u (fun y => code (v y)) →
        Reads u (fun y => f (r y) (.x (.inr (v y)))))
    (b : ∀ j : Fin 5, Reads s (fun x => f x (left.symm (.inr j)))) :
    Reads s (fun x => f x (i x)) := by
  let A := fun x => Bits (I x)
  let B := fun x => Stage (I x)
  let C := fun x => A x ⊕ B x
  apply Reads.side (A:=C) (D:=fun x => Row (I x)) (n:=5)
    (fun _ => left) (v:=i) a f _ b
  let t := Computes.extend s (labels C)
  let k := fun y : Sigma C => y.1
  exact Reads.sum (A:=fun y => A (k y)) (B:=fun y => B (k y))
    (v:=fun y => y.2) (Computes.inner s (labels C)) (fun y z => f (k y) (.x z))
    (p (fun y : Σ z, A (k z) => k y.1) ((Computes.outer s (labels C)).weaken (labels (fun y => A (k y))))
      (fun y => y.2) (Computes.inner t _))
    (q (fun y : Σ z, B (k z) => k y.1) ((Computes.outer s (labels C)).weaken (labels (fun y => B (k y))))
      (fun y => y.2) (Computes.inner t _))

theorem rightCases {i : ∀ x, Col (I x)} (a : Computes s (fun x => code (i x)))
    (f : ∀ x, Col (I x) → U)
    (p : ∀ {Y : Type} {u : Y → Word} (r : Y → Ω), Computes u (fun y => s (r y)) →
      ∀ v : ∀ y, Rows (I (r y)), Computes u (fun y => code (v y)) →
        Reads u (fun y => f (r y) (.b (.inl (v y)))))
    (q : ∀ {Y : Type} {u : Y → Word} (r : Y → Ω), Computes u (fun y => s (r y)) →
      ∀ v : ∀ y, Stage (I (r y)), Computes u (fun y => code (v y)) →
        Reads u (fun y => f (r y) (.b (.inr (v y)))))
    (b : ∀ j : Fin 3, Reads s (fun x => f x (right.symm (.inr j)))) :
    Reads s (fun x => f x (i x)) := by
  let A := fun x => Rows (I x)
  let B := fun x => Stage (I x)
  let C := fun x => A x ⊕ B x
  apply Reads.side (A:=C) (D:=fun x => Col (I x)) (n:=3)
    (fun _ => right) (v:=i) a f _ b
  let t := Computes.extend s (labels C)
  let k := fun y : Sigma C => y.1
  exact Reads.sum (A:=fun y => A (k y)) (B:=fun y => B (k y))
    (v:=fun y => y.2) (Computes.inner s (labels C)) (fun y z => f (k y) (.b z))
    (p (fun y : Σ z, A (k z) => k y.1) ((Computes.outer s (labels C)).weaken (labels (fun y => A (k y))))
      (fun y => y.2) (Computes.inner t _))
    (q (fun y : Σ z, B (k z) => k y.1) ((Computes.outer s (labels C)).weaken (labels (fun y => B (k y))))
      (fun y => y.2) (Computes.inner t _))

#print axioms leftCases
#print axioms rightCases
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
