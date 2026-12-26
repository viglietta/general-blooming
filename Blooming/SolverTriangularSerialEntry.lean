import SolverTriangularSerialCases
import SolverTriangularSerialPad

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

variable {i : ∀ x, Bits (I x)} {j : ∀ x, Rows (I x)}
  {k l : ∀ x, Stage (I x)}

theorem indexEq {d : Ω → ℕ} {v w : ∀ x, Fin (d x)}
    (a : Count s (fun x => (v x).val)) (b : Count s (fun x => (w x).val)) :
    Computes s (fun x => [decide (v x = w x)]) := by
  apply (sameNat a b).change
  intro x
  simp only [Fin.ext_iff]

theorem stageData (a : Computes s (fun x => code (k x))) :
    Count s (fun x => (k x).1.val) ∧ Reads s (fun x => (k x).2) := by
  have t : Computes s (fun x => pairWords (ones (k x).1.val) [(k x).2]) := a
  exact ⟨t.fst,Reads.bit t.snd⟩

theorem interior (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) (a : Computes s (fun x => code (i x)))
    (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => entry (I x) (.x (.inl (i x))) (.b (.inl (j x)))) := by
  apply ((padReader h ord (q:=i) (j:=j) a b).map
    (fun z => z.map (fun u => (bad u.1,u.2)))).change
  intro x
  simp only [contact,Option.map_map,Function.comp_def,entry,rect]

theorem east (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) (a : Computes s (fun x => code (i x)))
    (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => entry (I x) (.x (.inl (i x))) (.b (.inr (k x)))) := by
  obtain ⟨u,c⟩ := stageData (I:=I) (k:=k) b
  have t := indexEq (v:=fun x => (k x).1)
    (w:=fun x => index (Sum.inl (β:=Rows (I x)) (i x))) u (leftStage h ord (i:=i) a)
  exact Reads.cond t (c.map (fun d => some (wall d,full))) (Reads.const _ none)

theorem south (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) (a : Computes s (fun x => code (k x)))
    (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => entry (I x) (.x (.inr (k x))) (.b (.inl (j x)))) := by
  obtain ⟨u,c⟩ := stageData (I:=I) (k:=k) a
  have t := indexEq (v:=fun x => (k x).1)
    (w:=fun x => index (Sum.inr (α:=Bits (I x)) (j x))) u (rightStage h ord (j:=j) b)
  exact Reads.cond t (c.map (fun d => some (full,wall d))) (Reads.const _ none)

theorem corner (a : Computes s (fun x => code (k x))) (b : Computes s (fun x => code (l x))) :
    Reads s (fun x => entry (I x) (.x (.inr (k x))) (.b (.inr (l x)))) := by
  obtain ⟨u,c⟩ := stageData (I:=I) (k:=k) a
  obtain ⟨v,d⟩ := stageData (I:=I) (k:=l) b
  have t := indexEq (v:=fun x => (k x).1) (w:=fun x => (l x).1) u v
  have w := sameNat u (Count.add v (Count.const s 1))
  exact Reads.cond t (c.map (fun z => some (full,wall z)))
    (Reads.cond w (d.map (fun z => some (wall z,full))) (Reads.const _ none))

#print axioms interior
#print axioms corner
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
