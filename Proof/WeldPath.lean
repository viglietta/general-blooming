import WeldBase

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def Extra {f : File} {r : ContactPolicy} (M : Motion (solid f) r) : Prop :=
  ∀ t ∈ Corner.Time,
    (∀ i j, seam f i j →
      ∀ P ∈ polygon (solid f) i, ∀ Q ∈ polygon (solid f) j,
        sqDist (M.send i P t) (M.send j Q t) = sqDist P Q) ∧
    (∀ i j, ∀ P ∈ polygon (solid f) i, ∀ Q ∈ polygon (solid f) j,
      inner f i P → inner f j Q → M.send i P t = M.send j Q t → P = Q)

def possible (f : File) (r : ContactPolicy) (b : Bool) :=
  ∃ M : Motion (solid f) r, Extra (f:=f) M ∧ (b = true → M.Strict)

def region (f : File) (r : ContactPolicy) (b : Bool) :=
  {y : Positions f | Occurrence.Affine.test (embed f) r b (start (embed f)) (finish (embed f)) y ∧
    locked f y ∧ clear f y}

variable {f : File} {r : ContactPolicy} {b : Bool}

theorem possible_iff (h : Gate.Legal .general f) (r : ContactPolicy) (b : Bool) :
    possible f r b ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  refine ⟨fun ⟨M,_,k⟩ => ⟨M,k⟩,?_⟩
  rintro ⟨M,k⟩
  have no (i j : Rows f) : ¬ seam f i j := fun x => h.faces.nonflat i j x.1 x.2
  have uniq {i P} (a : inner f i P) : single (solid f) P i :=
    fun j hj => (a j hj).resolve_right (no _ _)
  refine ⟨M,?_,k⟩
  intro t ht
  refine ⟨fun i j x => (no i j x).elim,?_⟩
  intro i j P hp Q hq a c e
  have g := M.safe i j P hp Q hq t ht e
  cases r with
  | original => exact g
  | openFaces =>
    have u : i = j := g (uniq a) (uniq c)
    subst j
    apply FiniteDrawing.equal
    rw [← M.rigid i P hp Q hq t ht,e]
    simp [sqDist]

private def sampledAt (f : File) (M : Motion (solid f) r) (t : ℝ) : Positions f :=
  expand (embed f) (Corner.sample M t)

private theorem graph_at (M : Motion (solid f) r) {t : ℝ} (ht : t ∈ Corner.Time)
    (i : Rows f) (P X : Point) :
    Separation.Graph (start (embed f) i) (sampledAt f M t i) P X ↔
      P ∈ polygon (solid f) i ∧ X = M.send i P t := by
  have h : Occurrence.Affine.congruent (embed f) (start (embed f)) (sampledAt f M t) :=
    fun d => (rigid_expand (embed f) _ d).mpr (Corner.sampled_rigid M ht d)
  rw [Occurrence.Affine.graph _ h,inside_iff]
  change P ∈ polygon (solid f) i ∧ Lift (embed f) i (expand (embed f) (Corner.sample M t) i) P X ↔ _
  rw [lift_expand]
  apply and_congr_right
  intro hp
  refine ⟨Corner.actual M ht i hp,?_⟩
  rintro rfl
  exact Corner.sampled_lift M ht i hp

private theorem extra_iff (M : Motion (solid f) r) :
    Extra (f:=f) M ↔ ∀ t ∈ Corner.Time,
      locked f (sampledAt f M t) ∧ clear f (sampledAt f M t) := by
  constructor
  · intro h t ht
    refine ⟨fun i j e a b => (h t ht).1 i j e _ (Corner.vertex (index (embed f) i a))
       _ (Corner.vertex (index (embed f) j b)),?_⟩
    intro i j P Q X p q u v
    obtain ⟨hp,z⟩ := (graph_at M ht i P X).mp p
    obtain ⟨hq,w⟩ := (graph_at M ht j Q X).mp q
    exact (h t ht).2 i j P hp Q hq u v (z.symm.trans w)
  intro h t ht
  obtain ⟨rig,cl⟩ := h t ht
  constructor
  · intro i j e P hp Q hq
    apply Corner.Lift.distance (Corner.sampled_rigid M ht j) hq (Corner.sampled_lift M ht j hq)
    intro v
    rw [Corner.symmetry,Corner.symmetry P]
    apply Corner.Lift.distance (Corner.sampled_rigid M ht i) hp (Corner.sampled_lift M ht i hp)
    intro u
    obtain ⟨a,rfl⟩ := onto (embed f) i u
    obtain ⟨b,rfl⟩ := onto (embed f) j v
    rw [Corner.symmetry,Corner.symmetry (index (embed f) j b).val.1]
    exact rig i j e a b
  · intro i j P hp Q hq u v eq
    exact cl i j P Q _ ((graph_at M ht i P _).mpr ⟨hp,rfl⟩)
      ((graph_at M ht j Q _).mpr ⟨hq,eq⟩) u v

private theorem to_region {y : Positions f}
    (hf : Occurrence.Affine.congruent (embed f) (start (embed f)) (finish (embed f)))
    (hy : Good (embed f) r y)
    (hc : locked f y ∧ clear f y)
    (hs : b = true → y = start (embed f) ∨ Exact (embed f) y) :
    y ∈ region f r b := by
  refine ⟨(Occurrence.Affine.test_iff _ _ _ _ _ _).mpr ⟨hf,?_⟩,hc⟩
  cases b
  · exact (admissible_iff _ _ _).mpr hy
  rcases hs rfl with h|h
  · exact Or.inl h
  exact Or.inr ⟨(admissible_iff _ _ _).mpr hy,(contact_iff _ _).mpr h⟩

private theorem of_region {y : Positions f} (h : y ∈ region f r b) :
    Good (embed f) r y ∧ (b = true → y = start (embed f) ∨ Exact (embed f) y) := by
  have t := ((Occurrence.Affine.test_iff _ _ _ _ _ _).mp h.1).2
  cases b
  · exact ⟨(admissible_iff _ _ _).mp t,by simp⟩
  change y = start (embed f) ∨ _ at t
  rcases t with z|⟨g,k⟩
  · subst y
    exact ⟨(good_expand (embed f) r (Corner.start (solid f))).mpr (Corner.initial_good (solid f) r),fun _ => Or.inl rfl⟩
  exact ⟨(admissible_iff _ _ _).mp g,fun _ => Or.inr ((contact_iff _ _).mp k)⟩

private def live (f : File) (r : ContactPolicy) (b : Bool) :=
  {y : Positions f | y ∈ region f r b ∧ (b = true → Exact (embed f) y)}

private theorem of_live (h : JoinedIn (region f r b) (start (embed f)) (finish (embed f))) :
    JoinedIn (insert (start (embed f)) (live f r b)) (start (embed f)) (finish (embed f)) := by
  apply h.mono
  intro y hy
  by_cases e : y = start (embed f)
  · exact Set.mem_insert_iff.mpr (Or.inl e)
  exact Set.mem_insert_of_mem _ ⟨hy,fun t => ((of_region hy).2 t).resolve_left e⟩

private theorem target_live (h : JoinedIn (region f r b) (start (embed f)) (finish (embed f))) :
    finish (embed f) ∈ live f r b := by
  refine ⟨h.target_mem,?_⟩
  rintro rfl
  have m : JoinedIn (insert (start (embed f)) (strictFree (embed f) r))
      (start (embed f)) (finish (embed f)) := by
    apply (of_live h).mono
    intro y hy
    rcases Set.mem_insert_iff.mp hy with e|k
    · exact Set.mem_insert_iff.mpr (Or.inl e)
    exact Set.mem_insert_of_mem _ ⟨(of_region k.1).1,k.2 rfl⟩
  have z := Corner.finish_mem ((strict_corner_iff _ _).mp m)
  exact (exact_expand (embed f) (Corner.finish (solid f))).mpr z.2

theorem path_iff (f : File) (r : ContactPolicy) (b : Bool) :
    JoinedIn (region f r b) (start (embed f)) (finish (embed f)) ↔ possible f r b := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (JoinedIn.insert_iff_positive (target_live h)).mp (of_live h)
    let w := fun t : ℝ => p.extend (t/4)
    have ini : w 0 = start (embed f) := by simp [w]
    have pos (t : ℝ) (ht : t ∈ Corner.Time) (a : 0 < t) : w t ∈ live f r b := by
      have u : t/4 ∈ unitInterval := ⟨by linarith,by linarith [ht.2]⟩
      unfold w
      rw [p.extend_apply u]
      exact hp _ (show 0 < t/4 by linarith)
    have ok (t : ℝ) (ht : t ∈ Corner.Time) : w t ∈ region f r b := by
      rcases ht.1.eq_or_lt with z|a
      · subst t
        rw [ini]
        exact h.source_mem
      exact (pos t ht a).1
    have tracks : Tracks (embed f) r w :=
      ⟨p.continuous_extend.comp (continuous_id.div_const 4),ini,by simp [w],
        fun t ht => (of_region (ok t ht)).1⟩
    have give : ∃ M : Motion (solid f) r, Follows (embed f) M w ∧ (b = true → M.Strict) := by
      cases b
      · obtain ⟨M,hM⟩ := ((tracks_iff _ _ _).mp tracks).2
        exact ⟨M,hM,by simp⟩
      obtain ⟨M,hM,z⟩ := ((strict_tracks_iff _ _ _).mp
        ⟨tracks,fun t ht a => (pos t ht a).2 rfl⟩).2
      exact ⟨M,hM,fun _ => z⟩
    obtain ⟨M,m,k⟩ := give
    refine ⟨M,(extra_iff M).mpr ?_,k⟩
    intro t ht
    have c := (ok t ht).2
    rw [sampled _ m t ht] at c
    exact c
  rintro ⟨M,a,s⟩
  let w := sampledAt f M
  have c : Continuous w := (expand_cont _).comp
    (continuous_pi fun i => continuous_pi ((Corner.path M).cont i))
  have tracks : Tracks (embed f) r w :=
    (tracks_iff _ _ _).mpr ⟨c,M,fun _ _ _ _ => rfl⟩
  have g := (tracks.2.2.2 4 ⟨by norm_num,le_rfl⟩).1
  rw [tracks.2.2.1] at g
  refine JoinedIn.ofLine (f := fun t => w (4*t)) ?_ ?_ ?_ ?_
  · exact (c.comp (continuous_const.mul continuous_id)).continuousOn
  · simpa using tracks.2.1
  · simpa using tracks.2.2.1
  rintro _ ⟨t,⟨ht,hs⟩,rfl⟩
  have m : 4*t ∈ Corner.Time := ⟨by linarith,by linarith⟩
  refine to_region g (tracks.2.2.2 _ m) ((extra_iff M).mp a _ m) ?_
  intro e
  rcases ht.eq_or_lt with z|pos
  · subst t
    exact Or.inl (by simpa using tracks.2.1)
  exact Or.inr ((exact_expand (embed f) (Corner.sample M (4*t))).mpr (Corner.exact_sample M (s e) m (by linarith)))

#print axioms path_iff
#print axioms possible_iff

end Welded
end
