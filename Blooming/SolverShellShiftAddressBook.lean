import SolverShellShiftAddrRead
import SolverTriangularSerialSide

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

structure AddressBook (s : Ω → Word) {n : Ω → ℕ} (I : ∀ x, SingleCut.Instance (n x)) : Prop where
  count : Count s (fun x => Fintype.card (Bits (I x)))
  rows : Serial.Listed s (fun x => Row (I x))
  cols : Serial.Listed s (fun x => Col (I x))

namespace AddressBook

theorem lift (h : AddressBook s I) {Y : Type} {v : Y → Word} (f : Y → Ω)
    (u : Computes v (fun y => s (f y))) : AddressBook v (fun y => I (f y)) :=
  ⟨h.count.lift f u,h.rows.lift f u,h.cols.lift f u⟩

variable (h : AddressBook s I) (ord : ∀ x, BlockOrder (I x))
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
include h

theorem left (a : Computes s (fun x => Serial.code (l x))) :
    Slot s (assigned ord) (fun x => .inl (l x)) :=
  leftSlot ord h.count l (h.rows.tag id (Computes.source s) (i:=l) a)
    (h.rows.rank (i:=l) a)

theorem right (a : Computes s (fun x => Serial.code (k x))) :
    Slot s (assigned ord) (fun x => .inr (k x)) :=
  rightSlot ord h.count k (h.cols.tag id (Computes.source s) (i:=k) a)
    (h.cols.rank (i:=k) a)

theorem rowNum (a : Computes s (fun x => Serial.code (l x))) :
    Count s (fun x => (assigned ord x).rowNum (l x)) := by
  let A := fun x => Row (I x)
  let c := Serial.labels A
  have all := h.lift Sigma.fst (Computes.outer s c)
  have e := all.left (fun y => ord y.1) (l:=fun y => y.2) (Computes.inner s c)
  exact Count.rank (A:=A) (c:=c) (l:=fun x => Serial.list (A x))
    (key:=fun x => (assigned ord x).rowKey) (i:=l)
    h.rows.words (fun _ => Serial.nodup _) (fun _ => Serial.total)
    e.priority (h.left ord (l:=l) a).priority

theorem colNum (a : Computes s (fun x => Serial.code (k x))) :
    Count s (fun x => (assigned ord x).colNum (k x)) := by
  let A := fun x => Col (I x)
  let c := Serial.labels A
  have all := h.lift Sigma.fst (Computes.outer s c)
  have e := all.right (fun y => ord y.1) (k:=fun y => y.2) (Computes.inner s c)
  exact Count.rank (A:=A) (c:=c) (l:=fun x => Serial.list (A x))
    (key:=fun x => (assigned ord x).colKey) (i:=k)
    h.cols.words (fun _ => Serial.nodup _) (fun _ => Serial.total)
    e.priority (h.right ord (k:=k) a).priority

#print axioms rowNum
#print axioms colNum
end AddressBook
end FreeNet.Distributed.Twelve.ShellScale.Code
