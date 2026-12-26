import DividerDrawing
import DividerPhaseAttempt
import DividerPhaseInsideImages

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Twelve
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (G : T.Physical) (h0 : T.Safe 0) (h1 : T.Safe 1)

def trial : X.data.Attempt first last where
  move d s P := X.move d P s.val
  cont _ _ hp := (X.cont h1 hp).comp continuous_subtypeVal
  rigid _ s _ hp _ hq := X.moving_rigid hp hq s.property
  start _ _ hp := X.at_start hp
  finish _ _ hp := X.at_finish hp
  keeps _ _ a _ hp hq s := X.attempt h0 h1 _ _ a _ hp hq _ s.property

variable (M : X.data.Attempt first last)
include h0 h1 in
theorem same (c : M.clean) : M.original := by
  intro s d e P hp Q hq eq
  rcases s.property.1.eq_or_lt with z|z
  · rw [show s = first from Subtype.ext z.symm,M.start d _ hp,M.start e _ hq] at eq
    exact eq
  exact ((X.net_exact h0 h1 hp hq).mp ((c s z d e P hp Q hq).mp eq)).1

include G h0 in
theorem open_of_same (c : M.original) : M.clear := by
  intro s d e ne P hp Q hq
  exact X.avoid G h0 (f:=fun i => M.move i s) (c s) ne hp (member hq)

include G h0 h1
theorem weakest {r} (c : Drawing.Allows M r) : M.clear := by
  cases r with
  | interior => exact c
  | original => exact X.open_of_same G h0 M c
  | strict => exact X.open_of_same G h0 M (X.same h0 h1 M c)

theorem strongest (c : M.clean) (r) : Drawing.Allows M r := by
  cases r with
  | interior => exact X.open_of_same G h0 M (X.same h0 h1 M c)
  | original => exact X.same h0 h1 M c
  | strict => exact c

theorem all_rules (H : X.ExactBloom) (r) : X.data.Blooms r :=
  ⟨X.pathOf H,X.strongest G h0 h1 _ (X.path_clean h0 h1 H) r⟩

theorem hit (c : ¬M.clear) : M.collision := by
  unfold Drawing.Attempt.clear at c
  push Not at c
  obtain ⟨s,d,e,ne,P,hp,Q,hq,eq⟩ := c
  have p := member hp
  have q := member hq
  have bad : P ≠ Q := by
    rintro rfl
    exact ne (X.only G h0 hp q)
  refine ⟨s,lt_of_le_of_ne s.property.1 ?_,lt_of_le_of_ne s.property.2 ?_,d,e,ne,P,hp,Q,hq,eq⟩
  · intro a
    rw [show s = first from Subtype.ext a.symm,M.start d _ p,M.start e _ q] at eq
    exact bad eq
  · intro a
    rw [show s = last from Subtype.ext a,M.finish d _ p,M.finish e _ q] at eq
    exact bad ((X.net_exact h0 h1 p q).mp eq).1

#print axioms trial
#print axioms all_rules
#print axioms hit
end FreeNet.Distributed.DividerTree.Slabs.Actual
