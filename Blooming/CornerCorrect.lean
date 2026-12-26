import CornerPath

noncomputable section
namespace FiniteDrawing.Corner
open SaddleShell
variable {F : Type} {D : Data F} {r : ContactPolicy}
    (M : FiniteDrawing.Motion D r)

def sample (t : ℝ) : State D := fun d j => M.send d j.val.1 t

theorem sampled_rigid {t : ℝ} (ht : t ∈ Time) (d : F) :
    Rigid (sample M t d) := fun j k => M.rigid d _ (vertex j) _ (vertex k) t ht

theorem sampled_lift {t : ℝ} (ht : t ∈ Time) (d : F) {P : Point} (hp : P ∈ polygon D d) :
    Lift (sample M t d) P (M.send d P t) :=
  fun j => M.rigid d P hp _ (vertex j) t ht

theorem sampled_end : sample M 4 = finish D := by
  funext d j
  exact M.finish d j j.property

theorem actual {t : ℝ} (ht : t ∈ Time) (d : F) {P X : Point} (hp : P ∈ polygon D d)
    (h : Lift (sample M t d) P X) : X = M.send d P t :=
  (sampled_lift M ht d hp).unique (sampled_rigid M ht d) hp h

def path : Path D r where
  pos := sample M
  cont d j := M.continuous d _ (vertex j)
  begins := by
    funext d j
    exact M.start d _ (vertex j)
  ends := sampled_end M
  good := by
    intro t ht
    refine ⟨sampled_rigid M ht,?_,?_⟩
    · intro d e P hp hq Z a b X Y f g
      rw [← sampled_end M] at a b
      have h4 : (4:ℝ) ∈ Time := ⟨by norm_num,le_rfl⟩
      rw [actual M ht d hp f,actual M ht e hq g]
      exact M.retains d e P hp hq ((actual M h4 d hp a).symm.trans (actual M h4 e hq b)) t ht
    · intro d e P hp Q hq X f g
      exact M.safe d e P hp Q hq t ht ((actual M ht d hp f).symm.trans (actual M ht e hq g))

theorem correct (D : Data F) (r : ContactPolicy) :
    Nonempty (FiniteDrawing.Motion D r) ↔ Nonempty (Path D r) :=
  ⟨fun ⟨h⟩ => ⟨path h⟩,fun ⟨h⟩ => ⟨h.motion⟩⟩

#print axioms correct
end FiniteDrawing.Corner
