import SolverRelayPorts
import SolverRelayResult

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open Param Param.Address SourceSpace SingleCut
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} (d : Sweeps D)

theorem finish (a : Task D) (b : Bool) : accepts d (a.finish b) = b :=
  (base d (a:=a.finish b) rfl).trans rfl

theorem sound_edge (a : Live D) (i j : Port d a)
    (ih : ∀ b : Task D, b.rank < a.val.rank → accepts d b = true → b.success)
    (h : accepts d (child d a i j) = true) :
    JoinedIn (surface a.val.query) (point d a i) (point d a j) := by
  have step := down d a i j
  unfold child at h step
  by_cases e : direct d a i j
  · rcases e with eq|⟨_,eq⟩
    · exact same _ eq
    rw [eq]
    exact ⟨Path.refl _,fun _ => (anchor_mem (d a) j).1⟩
  rw [ite_eq_right e] at h step
  by_cases m : both d a i j ∧ save d a i j
  · rw [dite_eq_left m] at h step
    exact ih _ step h
  rw [dite_eq_right m,finish] at h
  contradiction

theorem sound (a : Task D) (h : accepts d a = true) : a.success := by
  induction a using WellFounded.induction (measure Task.rank).wf with
  | h a ih =>
    by_cases e : 0 < a.rank
    · let l : Live D := ⟨a,e⟩
      have path := (rule d l).mp h
      have all (i j : Port d l)
          (p : Reach (fun u v => accepts d (child d l u v) = true) i j) :
          JoinedIn (surface a.query) (point d l i) (point d l j) := by
        induction p with
        | refl => exact ⟨Path.refl _,fun _ => (anchor_mem (d l) _).1⟩
        | step edge _ tail => exact (sound_edge d l _ _ ih edge).trans tail
      have res := all _ _ path
      rw [point,point,src,dst,start,goal] at res
      rw [Task.success,Task.running e,ite_eq_right Bool.false_ne_true]
      exact res
    rw [base d (by omega),Task.base] at h
    unfold Task.success
    split at h
    · rename_i yes
      rw [ite_eq_left yes]
      exact h
    · rename_i no
      rw [ite_eq_right no]
      have eq : a.z = a.w := of_decide_eq_true h
      change JoinedIn _ a.z a.w
      rw [eq]
      exact ⟨Path.refl _,fun _ => a.goal⟩

#print axioms sound
end
end Bridge.Workspace.Relay
