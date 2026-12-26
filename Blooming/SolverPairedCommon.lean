import SolverPairedWriter
import SolverShellShiftSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge SaddleShell SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Bounded (Unshared unshared)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

abbrev SourceInput := NCLWord.Input
def source (i : SourceInput) : Word := NCLWord.encode i.2
abbrev Layout := ∀ i : SourceInput, Scheme i.2

def model (Z : Layout) (i : SourceInput) : Model i.2 :=
  (fixed_packet (Z i)).choose

theorem model_spec (Z : Layout) (i : SourceInput) :
    (model Z i).Z = Z i ∧ Matches (Source.Wire.wiring i.2) (model Z i) ∧
    (model Z i).Faithful ∧ ∀ r, (model Z i).staticInput.data.Blooms r ↔ i.2.canReverse :=
  (fixed_packet (Z i)).choose_spec

def Build : Prop :=
  ∃ (Z : Layout) (s : SourceInput → Word) (_ : Computes source s)
    (W : Writer s), ∀ i, Presented (model Z i) (W.drawing i)

theorem Build.of_source {Z : Layout} (W : Writer source)
    (H : ∀ i, Presented (model Z i) (W.drawing i)) : Build :=
  ⟨Z,source,Computes.source _,W,H⟩

theorem Build.of_wiring {Z : Layout}
    (W : Writer (fun i : SourceInput => Source.Wire.wiring i.2))
    (H : ∀ i, Presented (model Z i) (W.drawing i)) : Build :=
  ⟨Z,fun i => Source.Wire.wiring i.2,
    ⟨_,Source.Wire.writer_poly,fun i => Source.Wire.writer_spec i.2⟩,W,H⟩

def Correct (i : SourceInput) (w : Word) : Prop :=
  ∃ (B : Model i.2) (f : Binary.File), Physical.Drawing.decodeFile w = some f ∧
    Presented B (decodeRows f) ∧ B.Faithful

theorem Build.print (H : Build) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ i, Correct i (u (source i)) := by
  obtain ⟨Z,s,⟨v,t,q⟩,W,h⟩ := H
  obtain ⟨u,p,m⟩ := W.machine
  refine ⟨fun w => u (v w),polyTime_comp (g:=u) p t,fun i => ?_⟩
  obtain ⟨f,a,b⟩ := m i
  change Correct i (u (v (source i)))
  rw [q]
  exact ⟨model Z i,f,a,b.symm ▸ h i,(model_spec Z i).2.2.1⟩

theorem Correct.policies {i : SourceInput} {w : Word} (H : Correct i w)
    (r : ContactPolicy) (s : Bool) :
    i.2.canReverse ↔ Occurrence.Affine.onWord r s w := by
  obtain ⟨B,f,a,b,c⟩ := H
  exact (B.iff c _).symm.trans
    ((B.canonical_iff _).trans (b.answer a rfl r s).symm)

#print axioms Build.print
#print axioms Correct.policies
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
