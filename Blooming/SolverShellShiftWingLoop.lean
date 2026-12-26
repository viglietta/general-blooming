import SolverShellShiftLoop
import SolverShellShiftWingRun

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

namespace Chain
variable (C : Chain) (s : Bool) (m b : ℕ)

def body := (C.runTo s (m+1) b).join (Trail.single (C.outlet s m))
def around := if s then (C.body s m b).rev else C.body s m b

theorem clear (u : m < b) (v : b ≤ C.n) :
    (C.body s m b).Every (fun p => p ≠ C.entry s m) := by
  have t := lt_of_lt_of_le u v
  have y (p : Point) (e : mid m < coord s p) : p ≠ C.entry s m := by
    intro h
    rw [h,C.axis_entry] at e
    exact (lt_irrefl _ e)
  apply Trail.Every.join
  · exact (C.run_min s (m+1) b u).map (fun p h => y p ((C.mid_lt_lo t.le).trans_le h))
  exact Trail.every_one (y _ (by rw [C.axis_outlet]; exact (C.exit_range t).1))

end Chain

namespace WingRun
variable {K : Set Point} {P : Outline K} {q : ℕ} {C : Chain} {s : Bool} {m b : ℕ}
    (e : WingRun P C s (m+1) b) (A : Cuts C q)
    (inward : Trail.step P s (C.outlet s m) (C.entry s m))
include e A inward

theorem from_entry : Trail.step P s (C.entry s m) (C.nearEnd s (m+1)) := by
  have h : m < C.n := lt_of_lt_of_le e.valid e.last
  apply e.side.connector A (Trail.step_vertices inward).2 e.toSection.near_mem
    h (C.join_entry s m) (C.join_near s m)
  rw [C.axis_entry,C.axis_near]
  exact C.mid_lt_lo h.le

theorem body_run :
    Trail.Run P s (C.body s m b) (C.nearEnd s (m+1)) (C.outlet s m) := by
  have h : m < C.n := lt_of_lt_of_le e.valid e.last
  apply (e.full A).join (Trail.run_one _ _ _)
  exact e.side.rim A e.end_mem (Trail.step_vertices inward).1 (C.tip_on s b e.last)
    (C.rim_outlet _ _ h) (by rw [C.axis_outlet]; exact C.tip_after s b e.valid e.last)

theorem loop : Trail.Loop P (C.entry s m) (C.around s m b) := by
  have t := e.body_run A inward
  have v := C.clear s m b e.valid e.last
  have u := e.from_entry A inward
  cases s
  · exact t.close u inward v
  exact t.reverse.close inward u v.reverse

#print axioms loop
end WingRun
end FreeNet.Distributed.DividerSpine
