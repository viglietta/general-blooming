import CornerCorrect
import UpperCone

namespace FiniteDrawing.Corner
open SaddleShell

variable {F : Type} (D : Data F) (r : ContactPolicy)

def free := {x : State D | Good D r x}

theorem join_iff :
    JoinedIn (free D r) (start D) (finish D) ↔ Nonempty (FiniteDrawing.Motion D r) := by
  rw [correct]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨⟨fun t => p.extend (t/4),?_,?_,?_,?_⟩⟩
    · intro d j
      exact ((continuous_apply j).comp ((continuous_apply d).comp
        (p.continuous_extend.comp (continuous_id.div_const 4))))
    · simp
    · simp
    · intro t ht
      have h : t/4 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [p.extend_apply h]
      exact hp _
  · rintro ⟨p⟩
    refine JoinedIn.ofLine (f := fun t => p.pos (4*t)) ?_ ?_ ?_ ?_
    · have h : Continuous p.pos := continuous_pi (fun i => continuous_pi (p.cont i))
      exact (h.comp (continuous_const.mul continuous_id)).continuousOn
    · simpa using p.begins
    · simpa using p.ends
    · rintro _ ⟨t,⟨ht,hs⟩,rfl⟩
      exact p.good _ ⟨by linarith,by linarith⟩

#print axioms join_iff
end FiniteDrawing.Corner
