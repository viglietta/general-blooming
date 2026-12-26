import SourceTable
import DiskComplexity

namespace FreeNet.Program
open Complexity Bridge

def tableLang (r : Rule) : Language :=
  Source.Wire.recorded (fun i => bloom r i.2)

theorem table_complete (r : Rule) :
    TapeSpace.InPSPACE (tableLang r) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (tableLang r) :=
  Source.Table.complete _ (fun i => spec r i.2)

theorem exact_table {n : ℕ} (r : Rule) (I : SingleCut.Instance n) :
    tableLang r (Source.Wire.wiring I) ↔ bloom r I := by
  rw [spec r I]
  exact Source.Wire.recorded_iff I (fun i => bloom r i.2) (fun i => spec r i.2)

theorem bad_table (r : Rule) (w : Word) (h : ¬ Source.Table.canonical w) :
    ¬ tableLang r w := by
  rintro ⟨i,hi,_⟩
  exact h ⟨i,hi⟩

#print axioms FreeNet.Program.table_complete
end FreeNet.Program
