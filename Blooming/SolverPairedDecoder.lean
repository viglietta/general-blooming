import SolverShellShiftFiles
import DevelopPresentation

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

abbrev Matrix := List (List (Point × Point))
def contents (L : Matrix) : Data (Fin L.length) :=
  fun i => (L.get i).toFinset

variable {n : ℕ} {I : SingleCut.Instance n} {B : Model I}
  {L : Matrix} {f : Binary.File} {w : Word}

def Presented (B : Model I) (L : Matrix) : Prop :=
  ∃ D, B.Presents D ∧ Nonempty (Same (contents L) D)

theorem exact_corners (H : Same (contents L) B.corners) : Presented B L :=
  ⟨B.corners,⟨fun _ => Finset.Subset.refl _,fun _ _ h =>
    ⟨B.corner_point h,(B.pair.mp h).2⟩⟩,⟨H⟩⟩

theorem decoder (e : Physical.Drawing.decodeFile w = some f)
    (r : ContactPolicy) (s : Bool) :
    Occurrence.Affine.onWord r s w ↔ ExplicitFile.feasible (contents (decodeRows f)) r s := by
  have eq := (Physical.Drawing.decode_iff _ _).mp e
  subst w
  have copy : Same (Binary.data f) (contents (decodeRows f)) := by
    refine ⟨finCongr (by simp [decodeRows]),?_⟩
    intro i
    simp only [Binary.data,Binary.row,contents,List.get_eq_getElem,
      decodeRows,List.getElem_map]
    rfl
  refine Iff.trans ?_ (copy.equivalent)
  rw [Occurrence.Affine.onWord_iff]
  constructor
  · rintro ⟨g,h,ok⟩
    obtain rfl := Binary.injective h
    exact ok
  · exact fun ok => ⟨f,rfl,ok⟩

theorem Presented.answer (H : Presented B L)
    (e : Physical.Drawing.decodeFile w = some f) (p : decodeRows f = L)
    (r : ContactPolicy) (s : Bool) :
    Occurrence.Affine.onWord r s w ↔ B.staticInput.data.Blooms (Model.policy r s) := by
  obtain ⟨D,h,⟨a⟩⟩ := H
  subst L
  exact (decoder e r s).trans
    (a.equivalent.trans ((h.answer r s).trans (B.all_conventions r s)))

theorem Presented.size (H : Presented B L) (p : decodeRows f = L) :
    f.length = Fintype.card B.X.layout.Face := by
  obtain ⟨D,h,⟨a⟩⟩ := H
  have u := Fintype.card_congr a.labels
  rw [Fintype.card_fin] at u
  subst L
  simpa only [decodeRows,List.length_map] using u

#print axioms exact_corners
#print axioms Presented.answer
#print axioms Presented.size
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
