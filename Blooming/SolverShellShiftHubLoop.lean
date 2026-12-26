import SolverShellShiftWingLoop

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
open Chain (bridgeTip)
set_option maxHeartbeats 350000

namespace Chain
variable (C D : Chain) (s : Bool) (b d : ℕ)

def central :=
  ((Trail.single (bridgeTip true)).join (D.runTo true 0 d).rev).join (C.runTo false 0 b)

theorem anchor_left : C.nearEnd false 0 = (C.lo 0,C.start) := by
  simp [nearEnd,anchor,rail,slope,crossAt,start]

theorem anchor_right : C.nearEnd true 0 = (C.start,C.lo 0) := by
  simp [nearEnd,anchor,rail,slope,crossAt,start]

theorem long_turn (eq : C.w = D.w) (z : Point) :
    turn (D.nearEnd true 0) (C.nearEnd false 0) z = C.long D z.1 z.2 := by
  rw [C.anchor_left,D.anchor_right]
  simp only [turn,long,span,C.lo_eq D eq]
  ring

theorem avoid_bridge : (C.runTo s 0 b).Every (fun p => p ≠ bridgeTip false) := by
  refine (C.run_min s 0 b (Nat.zero_le _)).map (g:=fun p => p ≠ bridgeTip false) ?_
  intro p h e
  rw [e] at h
  have t := C.start_box.1
  cases s
  · change C.lo 0 ≤ 9/10 at h
    linarith
  change C.lo 0 ≤ 8/10 at h
  linarith

theorem avoid : (C.central D b d).Every (fun p => p ≠ bridgeTip false) := by
  apply Trail.Every.join _ (C.avoid_bridge false b)
  apply Trail.Every.join _ (D.avoid_bridge true d).reverse
  exact Trail.every_one (by norm_num [bridgeTip])

end Chain

variable {q : ℕ} {C D : Chain} {s : Bool} {b d : ℕ}
    {K : Set Point} {P : Outline K}

theorem WingRun.to_tip (e : WingRun P C s 0 b) (A : Cuts C q)
    (a : bridgeTip s ∈ P.verts) : Trail.step P s (C.tip s b) (bridgeTip s) := by
  apply e.side.rim A e.end_mem a (C.tip_on s b e.last) (C.rim_tip s)
  rw [show coord s (bridgeTip s) = 9/10 by cases s <;> rfl]
  rcases e.last.eq_or_lt with h|h
  · subst b
    rw [Chain.tip,ite_eq_right (lt_irrefl _),C.axis_far]
    exact lt_trans (by norm_num) C.last_bounds.1
  rw [Chain.tip,ite_eq_left h,C.axis_outlet]
  exact lt_trans (by norm_num) ((mid_bounds b).1.trans (C.exit_range h).1)

theorem center_loop (A : Cuts C q) (B : Cuts D q) (eq : C.w = D.w)
    (f : ∀ z ∈ K, 0 ≤ C.long D z.1 z.2)
    (z : Consecutive P (bridgeTip false) (bridgeTip true))
    (l : WingRun P C false 0 b) (r : WingRun P D true 0 d) :
    Trail.Loop P (bridgeTip false) (C.central D b d) := by
  have ha := Trail.step_vertices (s:=false) (P:=P)
    (a:=bridgeTip false) (b:=bridgeTip true) z
  have long : Consecutive P (D.nearEnd true 0) (C.nearEnd false 0) := by
    apply Trail.connect P r.toSection.near_mem l.toSection.near_mem
    · rw [D.anchor_right,C.anchor_left]
      intro e
      have g : D.start = C.lo 0 := congrArg Prod.fst e
      linarith only [g,D.start_bounds,C.start_box]
    intro p hp
    rw [C.long_turn D eq]
    exact f p hp
  have a := (Trail.run_one P false (bridgeTip true)).join
    (r.full B).reverse (r.to_tip B ha.2)
  exact (a.join (l.full A) long).close z (l.to_tip A ha.1) (C.avoid D b d)

#print axioms center_loop
end FreeNet.Distributed.DividerSpine
