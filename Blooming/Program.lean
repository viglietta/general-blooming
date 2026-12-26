import Disk
import SourceMarked
import Bridge.SourceHardness

namespace FreeNet.Program
noncomputable section

open Complexity Bridge Source.Marked
variable {n : ℕ} (I : SingleCut.Instance n)

def motion : Prop :=
  JoinedIn (safeDisk (net I) (selector I))
    ((rig (Edges I) (Gates I)).angles ((net I).start (start I))) (asSpin flat)

def interiorMotion : Prop :=
  let d := rig (Edges I) (Gates I)
  JoinedIn (d.openCores (net I) (selector I))
    (d.angles ((net I).start (start I))) (asSpin flat)

theorem motion_iff : motion I ↔ I.canReverse :=
  (all_plates (net I) (selector I) (gates I) (protected_or_net I) (initial I)).trans
    (reach_iff I)

theorem interior_iff : interiorMotion I ↔ I.canReverse :=
  (active_iff (net I) (selector I) (gates I) (protected_or_net I) (initial I)
    _ (disk_cores _ _) (Set.Subset.refl _)).trans (reach_iff I)

def diskLanguage : Language := fun w => motion (NCLWord.decode w).2
def openLanguage : Language := fun w => interiorMotion (NCLWord.decode w).2

theorem hard (A : Language) (h : TapeSpace.InPSPACE A) :
    PolyRed A diskLanguage ∧ PolyRed A openLanguage := by
  have h₁ : diskLanguage = NCLWord.language :=
    funext fun w => propext (motion_iff (NCLWord.decode w).2)
  have h₂ : openLanguage = NCLWord.language :=
    funext fun w => propext (interior_iff (NCLWord.decode w).2)
  rw [h₁,h₂]
  exact ⟨TwoRows.language_hard A h,TwoRows.language_hard A h⟩

theorem linear_count (w : Word) :
    let i := (NCLWord.decode w).2
    Fintype.card (Edges i) + Fintype.card (Gates i) + 8 ≤ 33*w.length + 75 := by
  have h₁ := NCLWord.decoded_size w
  have h₂ := count (NCLWord.decode w).2
  dsimp
  omega

theorem common_writer (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => NCLWord.encode (i w).2) ∧
      ∀ w, (A w ↔ motion (i w).2) ∧ (A w ↔ interiorMotion (i w).2) := by
  obtain ⟨i,ht,he⟩ := TwoRows.signed_hard A h
  exact ⟨i,ht,fun w => ⟨(he w).trans (motion_iff _).symm, (he w).trans (interior_iff _).symm⟩⟩

#print axioms FreeNet.Program.hard
#print axioms FreeNet.Program.common_writer
end
end FreeNet.Program
