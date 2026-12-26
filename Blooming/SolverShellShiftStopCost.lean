import SolverShellShiftMarkCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n j : Ω → ℕ}

theorem Count.stopAt {C : Ω → DividerSpine.Chain} (A : ∀ x, DividerSpine.Cuts (C x) (n x))
    (q : Count s n) (d : Count s (fun x => (C x).n)) (u : Count s j)
    (m : ∀ {Y : Type} {v : Y → Word} (f : Y → Ω), Computes v (fun y => s (f y)) →
      ∀ i : ∀ y, Fin (n (f y)), Count v (fun y => (i y).val) →
        Count v (fun y => (A (f y)).mark (i y))) :
    Count s (fun x => (A x).stopAt (j x)) := by
  apply splitWord (P:=fun x => j x < n x) (Count.lt u q)
  · let Y := {x // j x < n x}
    let i := fun y : Y => (⟨j y.val,y.property⟩ : Fin (n y.val))
    have z := Computes.source (fun y : Y => s y.val)
    have k := m (fun y : Y => y.val) z i (u.lift Subtype.val z)
    exact k.change fun y => congrArg Bridge.Emit.ones ((A y.val).stopAt_first (i y)).symm
  · have z := Computes.source (fun y : {x // ¬ j x < n x} => s y.val)
    exact (d.lift Subtype.val z).change fun y => by
      simp only [DividerSpine.Cuts.stopAt,dite_eq_right y.property]

namespace AddressBook
variable {I : ∀ x, SingleCut.Instance (n x)} {r D : Ω → ℝ}
    (h : AddressBook s I) (ord : ∀ x, BlockOrder (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (u : Count s j)
include h u

theorem rowStop :
    Count s (fun x => ((assigned ord x).rowCuts (S x)).stopAt (j x)) :=
  Count.stopAt (fun x => (assigned ord x).rowCuts (S x))
    (Count.groupCount (I:=I) h.count) (Count.sub h.rows.card (Count.const s 1)) u
    (fun f z i t => (h.lift f z).rowMark (fun y => ord (f y)) i t)

theorem colStop :
    Count s (fun x => ((assigned ord x).colCuts (S x)).stopAt (j x)) :=
  Count.stopAt (fun x => (assigned ord x).colCuts (S x))
    (Count.groupCount (I:=I) h.count) (Count.sub h.cols.card (Count.const s 1)) u
    (fun f z i t => (h.lift f z).colMark (fun y => ord (f y)) i t)

#print axioms rowStop
#print axioms colStop
end AddressBook
end FreeNet.Distributed.Twelve.ShellScale.Code
