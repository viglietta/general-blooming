import CoordStrictMotion
import CoordOccurrences

noncomputable section
namespace FiniteDrawing.Occurrence
open SaddleShell

variable (x : Binary.File)

def Exact (s : State x) : Prop :=
  ∀ d e, ∀ P ∈ polygon (Binary.data x) d, ∀ Q ∈ polygon (Binary.data x) e,
    ∀ X Y, Lift x d (s d) P X → Lift x e (s e) Q Y →
    ∀ Z W, Lift x d (finish x d) P Z → Lift x e (finish x e) Q W → (X = Y ↔ Z = W)

def strictFree (r : ContactPolicy) := {s : State x | Good x r s ∧ Exact x s}

theorem exact_expand (s : Corner.State (Binary.data x)) :
    Exact x (expand x s) ↔ Corner.Exact (Binary.data x) s := by
  unfold Exact Corner.Exact
  rw [← expand_finish]
  simp only [lift_expand]

theorem strict_expand (r : ContactPolicy) (s : Corner.State (Binary.data x)) :
    expand x s ∈ strictFree x r ↔ s ∈ Corner.strictFree (Binary.data x) r :=
  and_congr (good_expand x r s) (exact_expand x s)

theorem strict_collapse (r : ContactPolicy) {s : State x} (h : s ∈ strictFree x r) :
    collapse x s ∈ Corner.strictFree (Binary.data x) r := by
  rw [← strict_expand,expand_collapse x h.1.1]
  exact h

theorem strict_corner_iff (r : ContactPolicy) :
    JoinedIn (insert (start x) (strictFree x r)) (start x) (finish x) ↔
      JoinedIn (insert (Corner.start (Binary.data x)) (Corner.strictFree (Binary.data x) r))
        (Corner.start (Binary.data x)) (Corner.finish (Binary.data x)) := by
  rw [← expand_start,← expand_finish]
  constructor
  · intro p
    have a := p.map (collapse_cont x).continuousOn
    rw [collapse_expand,collapse_expand] at a
    apply a.mono
    rintro _ ⟨u,hu,rfl⟩
    rcases Set.mem_insert_iff.mp hu with e|m
    · rw [e,collapse_expand]
      exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (strict_collapse x r m)
  · intro p
    apply (p.map (expand_cont x).continuousOn).mono
    rintro _ ⟨u,hu,rfl⟩
    rcases Set.mem_insert_iff.mp hu with e|m
    · rw [e]
      exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ((strict_expand x r u).mpr m)

theorem strict_join_iff (r : ContactPolicy) :
    JoinedIn (insert (start x) (strictFree x r)) (start x) (finish x) ↔
      ∃ M : Motion (Binary.data x) r, M.Strict :=
  (strict_corner_iff x r).trans (Corner.strict_join_iff _ _)

#print axioms strict_join_iff
end FiniteDrawing.Occurrence
