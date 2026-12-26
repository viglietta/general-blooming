import SolverMoments
import SolverMomentScale

namespace Bridge.Workspace.Grid
open Complexity ConvexUnfolding

variable {X : Type} {s : X → Word} {D : X → ℕ}

theorem family (hd : Short s D) :
    ∃ w : X → ℕ → ℕ → ℤ, Walk.Entries s w ∧ ∀ x, Moments (D x) (w x) := by
  obtain ⟨k,hk,bound⟩ := hd.succ.indexWidth
  obtain ⟨a,ha,spec⟩ := weights (hd.lift Prod.fst (Countdown.first s))
    (Short.ofWord (Countdown.second s))
  let arg (x : X) (r : ℕ) := (x,counter (k x) (min r (D x + 1)))
  refine ⟨fun x r => a (arg x r),?_,?_⟩
  · intro Y u x r j ctx hr hj
    have idx := hr.minVal (hd.succ.lift x ctx)
    have query : Space u (fun y => Countdown.code s (arg (x y) (r y))) :=
      ctx.pair (idx.field (hk.lift x ctx))
    exact ha (fun y => arg (x y) (r y)) query hj
  · intro x r
    have eq : Controller.value (arg x r).2 = min r (D x + 1) :=
      counter_value ((min_le_right _ _).trans_lt (bound x))
    have h := spec (arg x r)
    refine ⟨h.1,fun p hp => ?_⟩
    have e : p = min r (D x + 1) ↔ p = r := by omega
    simpa only [eq,e] using h.2 p hp

#print axioms family
end Bridge.Workspace.Grid
