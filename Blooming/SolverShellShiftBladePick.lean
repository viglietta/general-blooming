import SolverShellShiftCorners

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon
open scoped Classical
set_option maxHeartbeats 350000

variable {J : Type} {r : ℝ} (D : Strip r J)

def outranks (b : Bool) (k j : J) : Prop :=
  if b then D.site j < D.site k else D.site k < D.site j

def compress (j : J) (b : Bool) : Prop :=
  5 < D.active.card ∧ j ∈ D.eligible ∧
  ∀ k, ¬ (k ∈ D.eligible ∧ D.outranks b k j)

def keep (j : J) (b : Bool) : Prop := j ∈ D.active ∧ ¬ D.compress j (!b)

def sampleAt (j : J) (b : Bool) :=
  if D.compress j b then
    if b then D.two j else D.one j
  else if b then D.dot j (D.b j) else D.dot j (D.l j)

theorem site_inj : Function.Injective D.site := by
  intro j k h
  by_contra ne
  rcases D.sep j k ne with u|u <;> linarith only [u,h]

theorem compress_left (h : 5 < D.active.card) (X : D.Ends) (j : J) :
    D.compress j false ↔ j = X.first := by
  constructor
  · rintro ⟨_,hj,w⟩
    exact D.site_inj (le_antisymm (le_of_not_gt fun e => w _ ⟨X.low,e⟩) (X.least _ hj))
  · rintro rfl
    exact ⟨h,X.low,fun k u => (X.least k u.1).not_gt u.2⟩

theorem compress_right (h : 5 < D.active.card) (X : D.Ends) (j : J) :
    D.compress j true ↔ j = X.last := by
  constructor
  · rintro ⟨_,hj,w⟩
    exact D.site_inj (le_antisymm (X.greatest _ hj) (le_of_not_gt fun e => w _ ⟨X.high,e⟩))
  · rintro rfl
    exact ⟨h,X.high,fun k u => (X.greatest k u.1).not_gt u.2⟩

theorem sample_set {p : Point} :
    p ∈ D.samples ↔ p = D.joint (1/2) ∨ p = D.joint (-(1/2)) ∨
      ∃ j, (D.keep j false ∧ p = D.sampleAt j false) ∨
           (D.keep j true ∧ p = D.sampleAt j true) := by
  rcases le_or_gt D.active.card 5 with h|h
  · have u (j : J) (b : Bool) : ¬ D.compress j b := fun w => (not_lt.mpr h) w.1
    rw [D.samples_small h]
    simp [core,pair,keep,sampleAt,u,and_or_left]
  obtain ⟨X⟩ := D.ends_exist h
  have low := (Finset.mem_filter.mp X.low).1
  have high := (Finset.mem_filter.mp X.high).1
  have ne : X.first ≠ X.last := by
    intro e
    have g := X.gap
    rw [e] at g
    linarith
  rw [D.samples_big h X]
  simp only [shortened,core,Finset.mem_insert,Finset.mem_biUnion,pair,Finset.mem_singleton,
    Finset.mem_erase,keep,sampleAt,Bool.not_false,Bool.not_true,D.compress_left h X,
    D.compress_right h X,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro (rfl|rfl|rfl|rfl|⟨j,⟨a,b,c⟩,d⟩)
    · exact .inr (.inr ⟨_,.inl ⟨⟨low,ne⟩,by simp⟩⟩)
    · exact .inr (.inr ⟨_,.inr ⟨⟨high,ne.symm⟩,by simp⟩⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    rcases d with d|d
    · exact .inr (.inr ⟨j,.inl ⟨⟨c,a⟩,by simpa [b] using d⟩⟩)
    exact .inr (.inr ⟨j,.inr ⟨⟨c,b⟩,by simpa [a] using d⟩⟩)
  · rintro (rfl|rfl|⟨j,w⟩)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    rcases w with ⟨⟨c,a⟩,e⟩|⟨⟨c,b⟩,e⟩
    · by_cases b : j = X.first
      · subst j; exact .inl (by simpa using e)
      exact .inr (.inr (.inr (.inr ⟨j,⟨a,b,c⟩,.inl (by simpa [b] using e)⟩)))
    by_cases a : j = X.last
    · subst j; exact .inr (.inl (by simpa using e))
    exact .inr (.inr (.inr (.inr ⟨j,⟨a,b,c⟩,.inr (by simpa [a] using e)⟩)))

#print axioms sample_set
end FreeNet.Distributed.Twelve.Strip
