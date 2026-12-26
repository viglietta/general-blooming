import SolverTriangularSerialEntry

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

open Bridge
open Source.Marked (Edges Gates net)
open ForkRelay (owner Uses Link slot)
open ForkTransfer (E V G)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

variable {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}

theorem bitRow (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, Bits (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => entry (I x) (.x (.inl (i x))) (k x)) := by
  apply rightCases (I:=I) (i:=k) b (fun x => entry (I x) (.x (.inl (i x))))
  · intro Y u r e j d
    exact interior (h.lift r e) (fun y => ord (r y)) (i:=fun y => i (r y)) (j:=j)
      (a.lift r e) d
  · intro Y u r e j d
    exact east (h.lift r e) (fun y => ord (r y)) (i:=fun y => i (r y)) (k:=j)
      (a.lift r e) d
  · have t := (innerBoard h).1.same (i:=i) (j:=fun x => Twelve.marked (I x)) a (markedCode h)
    intro j
    fin_cases j
    · exact Reads.test t (Reads.const s (some (low,top))) (Reads.const s none)
    · exact Reads.const s none
    · exact Reads.const s none

theorem wallRow (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, Stage (I x)}
    (a : Computes s (fun x => code (i x))) (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => entry (I x) (.x (.inr (i x))) (k x)) := by
  apply rightCases (I:=I) (i:=k) b (fun x => entry (I x) (.x (.inr (i x))))
  · intro Y u r e j d
    exact south (h.lift r e) (fun y => ord (r y)) (k:=fun y => i (r y)) (j:=j)
      (a.lift r e) d
  · intro Y u r e j d
    exact corner (I:=fun y => I (r y)) (k:=fun y => i (r y)) (l:=j) (a.lift r e) d
  · have t := sameNat (stageData (I:=I) (k:=i) a).1 (Count.const s 0)
    intro j
    fin_cases j
    · exact Reads.const s none
    · exact Reads.cond t (Reads.const s (some (top,full))) (Reads.const s none)
    · exact Reads.cond t (Reads.const s (some (bot,full))) (Reads.const s none)

theorem endRow (h : Computes s (fun x => NCLWord.encode (I x)))
    (j : Fin 5) (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => entry (I x) (left.symm (.inr j)) (k x)) := by
  apply rightCases (I:=I) (i:=k) b (fun x => entry (I x) (left.symm (.inr j)))
  · intro Y u r e i d
    have t := (innerBoard (h.lift r e)).2.same (i:=i) (j:=fun y => selector (I (r y))) d
      (selectorCode (I:=fun y => I (r y)) u)
    have w := Reads.test t (Reads.const u (some (bot,full))) (Reads.const u none)
    fin_cases j <;> first | exact w | exact Reads.const u none
  · intro Y u r e i d
    obtain ⟨p,q⟩ := innerBoard (h.lift r e)
    obtain ⟨z,c⟩ := stageData (I:=fun y => I (r y)) (k:=i) d
    have w := Reads.cond (sameNat z (p.sum q).card) (c.map (fun v => some (wall v,full)))
      (Reads.const u none)
    fin_cases j <;> first | exact Reads.const u none | exact w
  · intro m
    fin_cases j <;> fin_cases m <;> first
      | exact Reads.const s none
      | exact Reads.const s (some (top,full))
      | exact Reads.const s (some (bot,full))
      | exact Reads.const s (some (full,top))
      | exact Reads.const s (some (full,bot))

theorem cells (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) (a : Computes s (fun x => code (l x)))
    (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => entry (I x) (l x) (k x)) := by
  apply leftCases (I:=I) (i:=l) a (fun x z => entry (I x) z (k x))
  · intro Y u r e i d
    exact bitRow (h.lift r e) (fun y => ord (r y)) (i:=i) (k:=fun y => k (r y))
      d (b.lift r e)
  · intro Y u r e i d
    exact wallRow (h.lift r e) (fun y => ord (r y)) (i:=i) (k:=fun y => k (r y))
      d (b.lift r e)
  · intro j
    exact endRow h (k:=k) j b

#print axioms cells
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
