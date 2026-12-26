import SolverTriangularSerialUses
import SolverTriangularSerialSide
import DividerBoard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

open Source SingleCut Bridge
open ForkTransfer (E V)

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, Instance (n x)}

theorem relay (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => E (I x)) ∧ Listed s (fun x => V (I x)) := by
  let A := fun x => Marked.Edges (I x)
  let t := Computes.extend s (labels A)
  let d := fun x (i : A x) => 2 * Fintype.card (ForkRelay.Uses (Marked.net (I x)) i)
  have m : Count t (fun y => d y.1 y.2) :=
    Count.mul (Count.const t 2)
      (uses (h.weaken (labels A)) (i:=fun y => y.2) (Computes.inner s (labels A))).card
  have a := edges h
  have b := a.sigma (B:=fun x i => Fin (d x i)) (Listed.fin m)
  have c := a.sigma (B:=fun x i => Fin (d x i + 1)) (Listed.fin (Count.add m (Count.const t 1)))
  exact ⟨c.sum b,(gates h).sum b⟩

theorem boardSize (h : Computes s (fun x => NCLWord.encode (I x))) :
    Count s (fun x => Twelve.size (I x)) := by
  obtain ⟨a,b⟩ := relay h
  unfold Twelve.size
  apply Count.add (Count.const s 40)
  apply (Count.add a.card (Count.sub b.card a.card)).change
  intro x
  apply congrArg Bridge.Emit.ones
  dsimp only
  omega

theorem padding (h : Computes s (fun x => NCLWord.encode (I x))) :
    Count s (fun x => extraE (I x)) ∧ Count s (fun x => extraV (I x)) :=
  let t := Count.mul (Count.const s 4) (boardSize h)
  ⟨Count.sub t (relay h).1.card,Count.sub (Count.add t (Count.const s 20)) (relay h).2.card⟩

theorem innerBoard (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Twelve.Bits (I x)) ∧ Listed s (fun x => Rows (I x)) :=
  ⟨(relay h).1.sum (Listed.fin (padding h).1),(relay h).2.sum (Listed.fin (padding h).2)⟩

theorem stages (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Index (Twelve.Bits (I x)) (Rows (I x)) × Bool) :=
  let t := ((innerBoard h).1.sum (innerBoard h).2).card
  (Listed.fin (Count.add t (Count.const s 1))).prod (Listed.bool s)

theorem board (h : Computes s (fun x => NCLWord.encode (I x))) :
    Listed s (fun x => Twelve.Row (I x)) ∧ Listed s (fun x => Col (I x)) ∧
      Listed s (fun x => Twelve.Bits (I x)) ∧ Listed s (fun x => Rows (I x)) := by
  obtain ⟨a,b⟩ := innerBoard h
  have u := stages h
  exact ⟨(a.sum u).left,(b.sum u).right,a,b⟩

#print axioms board
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
