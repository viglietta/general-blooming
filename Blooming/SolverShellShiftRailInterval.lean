import SolverShellShiftTrack

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

namespace Chain
variable (C : Chain) (s : Bool) (a b : ℕ)

def rails : Trail :=
  ⟨2*(b-a)+1,fun j => if j%2=0 then C.nearEnd s (a+j/2) else C.farEnd s (a+j/2)⟩

theorem rails_begin : (C.rails s a b).pt 0 = C.nearEnd s a := by simp [rails]
theorem rails_end (h : a ≤ b) : (C.rails s a b).pt (C.rails s a b).steps = C.farEnd s b := by
  simp only [rails]
  rw [ite_eq_right (by omega : ¬ (2*(b-a)+1)%2=0),show a+(2*(b-a)+1)/2=b by omega]

theorem rails_min : (C.rails s a b).Every (fun p => C.lo a ≤ coord s p) := by
  intro j _
  have e : C.lo a ≤ C.lo (a+j/2) :=
    sub_le_sub_right (center_strict.monotone (Nat.le_add_right _ _)) _
  simp only [rails]
  split
  · rw [C.axis_near]; exact e
  rw [C.axis_far]; exact e.trans (C.lo_lt_hi _).le

end Chain

variable {K : Set Point} {P : Outline K} {q : ℕ} {C : Chain} {s : Bool} {a b : ℕ}

structure Section (P : Outline K) (C : Chain) (s : Bool) (a b : ℕ) : Prop where
  side : Tracks P C s
  valid : a ≤ b
  last : b ≤ C.n
  edge : ∀ j, a ≤ j → j ≤ b → Trail.step P s (C.nearEnd s j) (C.farEnd s j)

namespace Section
variable (e : Section P C s a b)
include e

theorem near_mem : C.nearEnd s a ∈ P.verts :=
  (Trail.step_vertices (e.edge _ le_rfl e.valid)).1

theorem far_mem : C.farEnd s b ∈ P.verts :=
  (Trail.step_vertices (e.edge _ e.valid le_rfl)).2

theorem adjacent (A : Cuts C q) {j : ℕ} (u : a ≤ j) (v : j < b) :
    Trail.step P s (C.farEnd s j) (C.nearEnd s (j+1)) := by
  apply e.side.connector A (Trail.step_vertices (e.edge j u v.le)).2
    (Trail.step_vertices (e.edge (j+1) (by omega) v)).1
    (v.trans_le e.last) (C.join_far s j) (C.join_near s j)
  rw [C.axis_far,C.axis_near]
  exact C.hi_lt_lo (by omega) (le_trans v e.last)

theorem run (A : Cuts C q) :
    Trail.Run P s (C.rails s a b) (C.nearEnd s a) (C.farEnd s b) := by
  refine ⟨C.rails_begin _ _ _,C.rails_end _ _ _ e.valid,?_⟩
  intro j h
  have g := e.valid
  simp only [Chain.rails] at h ⊢
  by_cases w : j%2=0
  · rw [ite_eq_left w,ite_eq_right (by omega : ¬ (j+1)%2=0),
      show a+(j+1)/2=a+j/2 by omega]
    exact e.edge _ (by omega) (by omega)
  rw [ite_eq_right w,ite_eq_left (by omega : (j+1)%2=0),
    show a+(j+1)/2=a+j/2+1 by omega]
  exact e.adjacent A (by omega) (by omega)

#print axioms run
end Section
end FreeNet.Distributed.DividerSpine
