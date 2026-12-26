import SolverShellShiftRailInterval

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

namespace Chain
variable (C : Chain) (s : Bool) (a b : ℕ)

def tip := if b < C.n then C.outlet s b else C.farEnd s b

def runTo :=
  if b < C.n then (C.rails s a b).join (Trail.pair (C.entry s b) (C.outlet s b))
  else C.rails s a b

theorem tip_on (h : b ≤ C.n) : C.OnRim s (C.tip s b) := by
  rcases h.eq_or_lt with e|e
  · subst b
    rw [tip,ite_eq_right (lt_irrefl _)]
    exact C.rim_far _
  rw [tip,ite_eq_left e]
  exact C.rim_outlet _ _ e

theorem tip_after {m : ℕ} (u : m < b) (v : b ≤ C.n) :
    C.exit m < coord s (C.tip s b) := by
  rcases v.eq_or_lt with e|e
  · subst b
    rw [tip,ite_eq_right (lt_irrefl _),axis_far]
    exact (C.exit_range u).2
  rw [tip,ite_eq_left e,axis_outlet]
  exact C.exit_strict u e

theorem run_min (e : a ≤ b) : (C.runTo s a b).Every (fun p => C.lo a ≤ coord s p) := by
  unfold runTo
  split
  · rename_i h
    have lt := lt_trans (C.lo_lt_hi b) (C.hi_lt_mid h.le)
    have t : C.lo a ≤ mid b :=
      (show C.lo a ≤ C.lo b from sub_le_sub_right (center_strict.monotone e) _).trans lt.le
    exact (C.rails_min s a b).join (Trail.every_two
      (show C.lo a ≤ coord s (C.entry s b) by rw [C.axis_entry]; exact t)
      (show C.lo a ≤ coord s (C.outlet s b) by rw [C.axis_outlet]; exact t.trans (C.exit_range h).1.le))
  exact C.rails_min _ _ _

end Chain

variable {K : Set Point} {P : Outline K} {q : ℕ} {C : Chain} {s : Bool} {a b : ℕ}

structure WingRun (P : Outline K) (C : Chain) (s : Bool) (a b : ℕ) : Prop extends
    Section P C s a b where
  outgoing : b < C.n → Trail.step P s (C.entry s b) (C.outlet s b)

namespace WingRun
variable (e : WingRun P C s a b)
include e

theorem end_mem : C.tip s b ∈ P.verts := by
  unfold Chain.tip
  split
  · exact (Trail.step_vertices (e.outgoing (by assumption))).2
  exact e.toSection.far_mem

theorem full (A : Cuts C q) :
    Trail.Run P s (C.runTo s a b) (C.nearEnd s a) (C.tip s b) := by
  unfold Chain.tip Chain.runTo
  split
  · rename_i h
    have t := e.outgoing h
    apply (e.toSection.run A).join (Trail.run_two t)
    apply e.side.connector A e.toSection.far_mem (Trail.step_vertices t).1
      h (C.join_far _ _) (C.join_entry _ _)
    rw [C.axis_far,C.axis_entry]
    exact C.hi_lt_mid h.le
  exact e.toSection.run A

#print axioms full
end WingRun
end FreeNet.Distributed.DividerSpine
