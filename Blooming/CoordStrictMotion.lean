import CoordStrict

noncomputable section
namespace FiniteDrawing
open SaddleShell
variable {F : Type} {D : Data F} {r : ContactPolicy}

def Motion.Strict (M : Motion D r) : Prop :=
  ∀ d e, ∀ P ∈ polygon D d, ∀ Q ∈ polygon D e, ∀ t ∈ Corner.Time, 0 < t →
    (M.send d P t = M.send e Q t ↔ M.send d P 4 = M.send e Q 4)

namespace Corner

def Exact (D : Data F) (x : State D) : Prop :=
  ∀ d e, ∀ P ∈ polygon D d, ∀ Q ∈ polygon D e,
    ∀ X Y, Lift (x d) P X → Lift (x e) Q Y →
    ∀ Z W, Lift (finish D d) P Z → Lift (finish D e) Q W → (X = Y ↔ Z = W)

def strictFree (D : Data F) (r : ContactPolicy) :=
  {x : State D | Good D r x ∧ Exact D x}

theorem initial_image {d : F} {P X : Point} (hp : P ∈ polygon D d)
    (h : Lift (start D d) P X) : X = P :=
  Lift.unique (y := start D d) (fun _ _ => rfl) hp (fun _ => rfl) h

theorem initial_good (D : Data F) (r : ContactPolicy) : Good D r (start D) := by
  refine ⟨fun _ _ _ => rfl,?_,?_⟩
  · intro d e P hp hq _ _ _ X Y f g
    exact (initial_image hp f).trans (initial_image hq g).symm
  · intro d e P hp Q hq X f g
    have eq := (initial_image hp f).symm.trans (initial_image hq g)
    subst Q
    cases r with
    | original => exact rfl
    | openFaces => exact fun _ he => he d hp

theorem finish_mem (h : JoinedIn (insert (start D) (strictFree D r)) (start D) (finish D)) :
    finish D ∈ strictFree D r := by
  rcases Set.mem_insert_iff.mp h.target_mem with e|m
  · refine ⟨e.symm ▸ initial_good D r,?_⟩
    intro d f P hp Q hq X Y u v Z W u' v'
    rw [e] at u v u' v'
    rw [initial_image hp u,initial_image hq v,initial_image hp u',initial_image hq v']
  · exact m

theorem exact_sample (M : Motion D r) (k : M.Strict) {t : ℝ}
    (ht : t ∈ Time) (pos : 0 < t) : Exact D (sample M t) := by
  intro d e P hp Q hq X Y u v Z W u' v'
  have h4 : (4:ℝ) ∈ Time := ⟨by norm_num,le_rfl⟩
  rw [← sampled_end M] at u' v'
  rw [actual M ht d hp u,actual M ht e hq v,actual M h4 d hp u',actual M h4 e hq v']
  exact k d e P hp Q hq t ht pos

theorem Path.strict (L : Path D r) (h : ∀ t ∈ Time, 0 < t → Exact D (L.pos t)) :
    L.motion.Strict := by
  intro d e P hp Q hq t ht pos
  exact h t ht pos d e P hp Q hq _ _ (L.lift hp ht) (L.lift hq ht) _ _
    (L.terminal hp) (L.terminal hq)

theorem strict_join_iff (D : Data F) (r : ContactPolicy) :
    JoinedIn (insert (start D) (strictFree D r)) (start D) (finish D) ↔
      ∃ M : Motion D r, M.Strict := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (JoinedIn.insert_iff_positive (finish_mem h)).mp h
    have inside (t : ℝ) (ht : t ∈ Time) (pos : 0 < t) :
        p.extend (t/4) ∈ strictFree D r := by
      have m : t/4 ∈ unitInterval := ⟨by linarith,by linarith [ht.2]⟩
      rw [p.extend_apply m]
      exact hp _ (show 0 < t/4 by linarith)
    let L : Path D r := {
      pos := fun t => p.extend (t/4)
      cont := fun d j => (continuous_apply j).comp ((continuous_apply d).comp
        (p.continuous_extend.comp (continuous_id.div_const 4)))
      begins := by simp
      ends := by simp
      good := by
        intro t ht
        rcases ht.1.eq_or_lt with z|pos
        · subst t
          simpa using initial_good D r
        · exact (inside t ht pos).1 }
    exact ⟨L.motion,L.strict (fun t ht pos => (inside t ht pos).2)⟩
  · rintro ⟨M,k⟩
    let L := path M
    refine JoinedIn.ofLine (f := fun t => L.pos (4*t)) ?_ ?_ ?_ ?_
    · have c : Continuous L.pos := continuous_pi (fun i => continuous_pi (L.cont i))
      exact (c.comp (continuous_const.mul continuous_id)).continuousOn
    · simpa using L.begins
    · simpa using L.ends
    · rintro _ ⟨t,⟨ht,hs⟩,rfl⟩
      rcases ht.eq_or_lt with z|pos
      · subst t
        simp [L.begins]
      · have m : 4*t ∈ Time := ⟨by linarith,by linarith⟩
        exact Set.mem_insert_of_mem _ ⟨L.good _ m,exact_sample M k m (by linarith)⟩

#print axioms strict_join_iff
end Corner
end FiniteDrawing
