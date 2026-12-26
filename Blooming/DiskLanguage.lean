import WeakDisk
import Program

namespace FreeNet.Program
noncomputable section
open Complexity Bridge Source.Marked

inductive Rule
  | weak
  | strict
  | clearance

def permitted {E V : Type} [Fintype E] [Fintype V] (G : Network E V) (j₀ : V) :
    Rule → Set (Angles E V)
  | .weak => weakDisk G j₀
  | .strict => strictDisk G j₀
  | .clearance => spaced G j₀

def bloom {n : ℕ} (r : Rule) (I : SingleCut.Instance n) :=
  JoinedIn (permitted (net I) (selector I) r)
    ((rig (Edges I) (Gates I)).angles ((net I).start (start I))) (asSpin flat)

def lang (r : Rule) : Language := fun w => bloom r (NCLWord.decode w).2

theorem spec {n : ℕ} (r : Rule) (I : SingleCut.Instance n) :
    bloom r I ↔ I.canReverse := by
  apply Iff.trans _ (reach_iff I)
  cases r
  · exact weak_disk_iff (net I) (selector I) (gates I) (protected_or_net I) (initial I)
  · exact strict_disk_iff (net I) (selector I) (gates I) (protected_or_net I) (initial I)
  · exact uniform_iff (net I) (selector I) (gates I) (protected_or_net I) (initial I)

theorem identity (r : Rule) : lang r = NCLWord.language :=
  funext fun w => propext (spec r (NCLWord.decode w).2)

theorem disk_hard (r : Rule) (A : Language) (h : TapeSpace.InPSPACE A) :
    PolyRed A (lang r) := by
  rw [identity]
  exact TwoRows.language_hard A h

theorem simultaneous (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => NCLWord.encode (i w).2) ∧
      ∀ w, (∀ r, A w ↔ bloom r (i w).2) ∧
        Fintype.card (Edges (i w).2) + Fintype.card (Gates (i w).2) + 8 ≤
          33*(NCLWord.encode (i w).2).length + 42 := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  refine ⟨i,time,fun w => ⟨fun r => (ok w).trans (spec r _).symm,?_⟩⟩
  have bounds := NCLWord.lengths (i w).2
  have size := count (i w).2
  omega

#print axioms FreeNet.Program.disk_hard
#print axioms FreeNet.Program.simultaneous
end
end FreeNet.Program
