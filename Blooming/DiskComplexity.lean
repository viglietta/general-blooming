import DiskLanguage
import SourceSpace

namespace FreeNet.Program
open Complexity Bridge

theorem membership (r : Rule) : TapeSpace.InPSPACE (lang r) := by
  rw [identity]
  exact SourceSpace.membership

theorem pspace_complete (r : Rule) :
    TapeSpace.InPSPACE (lang r) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (lang r) :=
  ⟨membership r,disk_hard r⟩

theorem one_machine :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
      ∀ w r, lang r w ↔ Accepts M w := by
  obtain ⟨M,h,ok⟩ := SourceSpace.membership
  exact ⟨M,h,fun w r => by rw [identity]; exact ok w⟩

theorem malformed {w : Word} (bad : NCLWord.parse w = none) (r : Rule) :
    ¬ lang r w := by
  rw [identity]
  exact NCLWord.malformed bad

#print axioms FreeNet.Program.pspace_complete
#print axioms FreeNet.Program.one_machine
end FreeNet.Program
