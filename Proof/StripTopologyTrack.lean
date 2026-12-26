import StripTopologyRestart
import StripPositiveTable
import StripSocketRim
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {q : ℕ} {C : Chain} {s : Bool} {K L : Set Point} {P : Outline K} {Q : Outline L}
  {p x y : Point} {a b : ℕ}

def Through (P : Outline K) (Q : Outline L) (s : Bool) (p : Point) :=
  ∃ x y, Trail.step P s x p ∧ Trail.step Q s p y ∧ turn x p y = 0

theorem reversed (h : Through P Q true p) : Through Q P false p := by
  obtain ⟨x,y,a,b,u⟩ := h
  refine ⟨y,x,b,a,?_⟩
  unfold turn at u ⊢
  linear_combination -u

theorem collinear (F : Form) (n : F.b ≠ 0)
    (u : F.val (coord s x,coord (!s) x) = 0) (v : F.val (coord s p,coord (!s) p) = 0)
    (w : F.val (coord s y,coord (!s) y) = 0) : turn x p y = 0 := by
  cases s
  · apply (mul_eq_zero.mp ((F.turn_eq (a:=x) (b:=p) false u v y).trans ?_)).resolve_left n
    rw [show F.val y = 0 from w,mul_zero]
  apply (mul_eq_zero.mp ((F.swap.turn_eq (a:=x) (b:=p) true
    ((F.swap_val x.1 x.2).trans u) ((F.swap_val p.1 p.2).trans v) y).trans ?_)).resolve_left
      (neg_ne_zero.mpr n)
  rw [(F.swap_val y.1 y.2).trans w,mul_zero]

def ArmEnd (P : Outline K) (C : Chain) (s : Bool) (b : ℕ) :=
  (∃ a, WingRun P C s a b) ∧ ∃ p, p ∈ P.verts ∧ C.OnRim s p ∧ coord s p < C.exit b

theorem first (e : WingRun P C s 0 b) (t : Chain.bridgeTip s ∈ P.verts) (h : b < C.n) :
    ArmEnd P C s b := by
  refine ⟨⟨0,e⟩,_,t,C.rim_tip s,?_⟩
  rw [show coord s (Chain.bridgeTip s) = 9/10 by cases s <;> rfl]
  exact lt_trans (by norm_num) ((mid_bounds b).1.trans (C.exit_range h).1)

theorem later (e : WingRun P C s (a+1) b)
    (t : Trail.step P s (C.outlet s a) (C.entry s a)) (h : b < C.n) :
    ArmEnd P C s b := by
  refine ⟨⟨_,e⟩,_,(Trail.step_vertices t).1,C.rim_outlet s _ (lt_trans e.valid h),?_⟩
  rw [C.axis_outlet]
  exact C.exit_strict e.valid h

theorem around (A : Cuts C q) (h : a < C.n) (e : ArmEnd P C s a)
    (f : WingRun Q C s (a+1) b) (v : Trail.step Q s (C.outlet s a) (C.entry s a)) :
    Through P Q s (C.entry s a) ∧ Through Q P s (C.outlet s a) := by
  obtain ⟨⟨d,t⟩,p,w,z,l⟩ := e
  obtain ⟨u,r⟩ := Trail.step_vertices (t.outgoing h)
  constructor
  · refine ⟨C.farEnd s a,C.nearEnd s (a+1),?_,f.from_entry A v,?_⟩
    · apply t.side.connector A t.toSection.far_mem u h (C.join_far _ _) (C.join_entry _ _)
      rw [C.axis_far,C.axis_entry]
      exact C.hi_lt_mid h.le
    apply collinear (s:=s) (A.line 0 (.inl (.inr ⟨a,h⟩))) C.T_pos.ne'
    · rw [A.join_val]; exact sub_eq_zero.mpr (C.join_far _ _)
    · rw [A.join_val]; exact sub_eq_zero.mpr (C.join_entry _ _)
    · rw [A.join_val]; exact sub_eq_zero.mpr (C.join_near _ _)
  refine ⟨C.tip s b,p,?_,?_,?_⟩
  · apply f.side.rim A f.end_mem (Trail.step_vertices v).1 (C.tip_on s b f.last)
      (C.rim_outlet s _ h)
    rw [C.axis_outlet]
    exact C.tip_after s b f.valid f.last
  · exact t.side.rim A r w (C.rim_outlet s _ h) z (by rw [C.axis_outlet];exact l)
  apply collinear (s:=s) (A.line 0 (.inr (.inl ()))) (neg_ne_zero.mpr C.T_pos.ne')
  · rw [A.rim_val]; exact sub_eq_zero.mpr (C.tip_on s b f.last)
  · rw [A.rim_val]; exact sub_eq_zero.mpr (C.rim_outlet s _ h)
  · rw [A.rim_val]; exact sub_eq_zero.mpr z

#print axioms around
end PairedInteger.Strip.Topology.Track
end
