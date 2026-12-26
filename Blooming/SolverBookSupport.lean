import SolverBookChordSet
import SolverBookScreen

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

open FanSample.Deck
open SaddleKin (point)

variable {L R : Set Pt}

structure Spine (r : ℝ) (a b : V) : Prop extends Backbone r a b where
  start : Front.depth r a = 0
  stop : Front.depth r b = 0

def LeftPins (r : ℝ) (a b : V) (L : Set Pt) :=
  ∀ x ∈ L, Front.depth r (SaddleKin.point x) = 0 ∧
    (x = coords b ∨ StripAt .left r a (SaddleKin.point x))

def RightPins (r : ℝ) (a b : V) (R : Set Pt) :=
  ∀ x ∈ R, Front.depth r (SaddleKin.point x) = 0 ∧
    (x = coords a ∨ StripAt .right r b (SaddleKin.point x))

structure Supported (r : ℝ) (a b p : V) (L : Set Pt) : Prop where
  level : Front.depth r p = 0
  side : projected a b p ≤ 0
  labels : projected a b p = 0 → coords p ∈ convexHull ℝ (L ∩ pins a b)

theorem left_axis (h : Spine r a b) (l : LeftPins r a b L) (m : coords p ∈ convexHull ℝ L) :
    Supported r a b p L := by
  have g := on_axis (a:=a) (b:=b) (p:=p) (L:=L) m (by
    intro x t
    rcases (l x t).2 with e|s
    · rw [e]
      exact ⟨by simp [projected,SaddleKin.point,coords,cross,sub,mul_comm],fun _ => .inr rfl⟩
    obtain ⟨z,c⟩ := cone_left h.toBackbone s.toCone
    exact ⟨z,fun e => .inl (congrArg coords (c e))⟩)
  exact ⟨support_plane m (fun x t => (l x t).1),g.1,g.2⟩

theorem right_axis (h : Spine r a b) (l : RightPins r a b R) (m : coords q ∈ convexHull ℝ R) :
    Supported r a b q R := by
  have g := on_axis (a:=a) (b:=b) (p:=q) (L:=R) m (by
    intro x t
    rcases (l x t).2 with e|s
    · rw [e]
      exact ⟨by simp [projected,SaddleKin.point,coords,cross,sub],fun _ => .inl rfl⟩
    obtain ⟨z,c⟩ := cone_right h.toBackbone s.toCone
    exact ⟨z,fun e => .inr (congrArg coords (c e))⟩)
  exact ⟨support_plane m (fun x t => (l x t).1),g.1,g.2⟩

theorem support_meet (h : Spine r a b) (l : Supported r a b p L) (k : Supported r a b q R)
    (lo : 0 < θ) (hi : θ ≤ π) (meet : (swing a b θ).move p = q) :
    p = q ∧ coords p ∈ convexHull ℝ (L ∩ R) := by
  obtain ⟨s,t⟩ := only_axis h.toBackbone h.start h.stop l.level k.level
    l.side k.side lo hi meet
  have v := l.labels s
  have g := k.labels t
  rw [pins_fixed h.toBackbone (p:=p) (convexHull_mono Set.inter_subset_right v) θ] at meet
  rw [← meet] at g
  exact ⟨meet,shared v g⟩

theorem wall_linear (d : Side) (o : V) :
    LinearTest (fun x => wall d o (SaddleKin.point x)) := by
  intro s t e p q
  cases d <;> simp only [wall,Side.X,Side.Y,SaddleKin.point,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    linarith only [congrArg (· * o.x) e,congrArg (· * o.y) e]

theorem linear_placed (P : SaddleShell.Placement) {f : Pt → ℝ} (v : LinearTest f) :
    LinearTest (fun x => f (P.f x)) := by
  intro s t e p q
  have k : P.f (s • p+t • q) = s • P.f p+t • P.f q := by
    rw [show s = 1-t by linarith only [e]]
    exact P.affine _ _ _
  exact (congrArg f k).trans (v _ _ e _ _)

theorem left_screened (h : Spine r a b) (u : Narrow θ) (l : LeftPins r a b L)
    (m : coords p ∈ convexHull ℝ L) : wall .right b ((swing a b θ).move p) ≤ 0 := by
  have z : ∀ y ∈ L, 0 ≤ -wall .right b (SaddleKin.point ((opened h.toBackbone θ).f y)) := by
    intro y hy
    rcases (l y hy).2 with e|v
    · rw [e,opened_apply,(fixed a b θ).2]
      simp [SaddleKin.point,wall,coords]
    exact neg_nonneg.mpr (left_support_wall h.toBackbone u v).le
  have t := nonneg (negative (linear_placed (opened h.toBackbone θ)
    (wall_linear .right b))) z m
  exact neg_nonneg.mp t

theorem right_screened (h : Spine r a b) (l : RightPins r a b R)
    (m : coords q ∈ convexHull ℝ R) : wall .left a q ≤ 0 := by
  refine neg_nonneg.mp (nonneg (negative (wall_linear .left a)) (fun z hz => ?_) m)
  rcases (l z hz).2 with e|v
  · rw [e]
    simp [SaddleKin.point,wall,coords]
  exact neg_nonneg.mpr (right_support_wall h.toBackbone v).le

#print axioms support_meet
#print axioms left_screened
#print axioms right_screened
end TriangleTree.Book.Clear
