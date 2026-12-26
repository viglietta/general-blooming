import FiniteDrawingBinary
namespace FiniteDrawing
open SaddleShell
variable {F G : Type} {D : Data F} {E : Data G}

structure Same (D : Data F) (E : Data G) where
  labels : F ≃ G
  records : ∀ d, D d = E (labels d)

namespace Same
variable (Z : Same D E)

def flip : Same E D where
  labels := Z.labels.symm
  records d := by rw [Z.records,Z.labels.apply_symm_apply]

theorem polygon_eq (d : F) : polygon D d = polygon E (Z.labels d) := by
  rw [polygon,polygon,Z.records]

theorem single_eq {P : Point} {d : F} (h : single D P d) :
    single E P (Z.labels d) := by
  intro b hb
  obtain ⟨a,rfl⟩ := Z.labels.surjective b
  exact congrArg Z.labels (h _ (by rwa [Z.polygon_eq]))

def pull {r} (M : Motion E r) : Motion D r where
  send d := M.send (Z.labels d)
  continuous d p hp := M.continuous _ _ ((Z.polygon_eq d) ▸ hp)
  start d p hp := M.start _ _ ((Z.polygon_eq d) ▸ hp)
  finish d v hv := M.finish _ _ ((Z.records d) ▸ hv)
  rigid d p hp q hq := M.rigid _ _ ((Z.polygon_eq d) ▸ hp) _ ((Z.polygon_eq d) ▸ hq)
  retains d e p hp hq :=
    M.retains _ _ _ ((Z.polygon_eq d) ▸ hp) ((Z.polygon_eq e) ▸ hq)
  safe := by
    intro d e p hp q hq t ht he
    have h := M.safe _ _ _ ((Z.polygon_eq d) ▸ hp) _ ((Z.polygon_eq e) ▸ hq) t ht he
    cases r with
    | original => exact h
    | openFaces =>
      exact fun a b => Z.labels.injective (h (Z.single_eq a) (Z.single_eq b))

include Z in
theorem answer (r : ContactPolicy) : Nonempty (Motion D r) ↔ Nonempty (Motion E r) :=
  ⟨fun ⟨M⟩ => ⟨Z.flip.pull M⟩,fun ⟨M⟩ => ⟨Z.pull M⟩⟩

end Same

namespace Binary
open Complexity

def language (r : ContactPolicy) : Language :=
  fun w => ∃ x : File, code x = w ∧ Nonempty (Motion (data x) r)

theorem exact_file (r : ContactPolicy) (x : File) :
    language r (code x) ↔ Nonempty (Motion (data x) r) := by
  constructor
  · rintro ⟨y,h,hM⟩
    exact injective h ▸ hM
  · exact fun h => ⟨x,rfl,h⟩

end Binary
end FiniteDrawing
