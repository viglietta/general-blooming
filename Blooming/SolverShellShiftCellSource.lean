import SolverShellShiftAddressBook
import SolverShellShiftCells
import SolverTriangularSerialBands

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge Schedule
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

theorem Serial.Policy.blocks {n : ℕ} {I : SingleCut.Instance n} (z : Serial.Policy I) :
    BlockOrder I := ⟨fun a => z.wall (.inl a),fun b => z.wall (.inr b)⟩

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ} {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))

include h
theorem addressBook : AddressBook s I := by
  obtain ⟨a,b,c,_⟩ := Serial.board h
  exact ⟨c.card,a,b⟩

abbrev schedule (ord : ∀ x, Serial.Policy (I x)) := assigned (fun x => (ord x).blocks)

variable (S : ∀ x, Scale (I x) (r x) (D x))
    (a : Scalar s r) (d : Scalar s D)
    (u : Computes s (fun x => Serial.code (l x))) (v : Computes s (fun x => Serial.code (k x)))
include a d u v

theorem readCellL : CellData s (r:=r) (fun x => ((schedule ord x).board (S x)).leftStrip (l x)) k := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have w := Serial.cells h ord (l:=l) (k:=k) u v
  obtain ⟨lo,hi⟩ := Serial.sndEndpoints (I:=I) (l:=l) (k:=k) w
  exact Slot.cellL (Z:=schedule ord) (l:=l) (k:=k)
    (z.left o (l:=l) u) (z.right o (k:=k) v) S a d
    (z.rowNum o (l:=l) u) (z.colNum o (k:=k) v)
    (w (fun q => [q.isSome])) lo hi
    (Flag.ofTest (w (fun q => [decide ((sndBand q).lo = (sndBand q).hi)])))

theorem readCellR : CellData s (r:=r) (fun x => ((schedule ord x).board (S x)).rightStrip (k x)) l := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have w := Serial.cells h ord (l:=l) (k:=k) u v
  obtain ⟨lo,hi⟩ := Serial.fstEndpoints (I:=I) (l:=l) (k:=k) w
  exact Slot.cellR (Z:=schedule ord) (l:=l) (k:=k)
    (z.left o (l:=l) u) (z.right o (k:=k) v) S a d
    (z.rowNum o (l:=l) u) (z.colNum o (k:=k) v)
    (w (fun q => [q.isSome])) lo hi
    (Flag.ofTest (w (fun q => [decide ((fstBand q).lo = (fstBand q).hi)])))

#print axioms readCellL
#print axioms readCellR
end FreeNet.Distributed.Twelve.ShellScale.Code
