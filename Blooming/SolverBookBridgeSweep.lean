import SolverBookBridgeGap
import SolverBookReaderFlat

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

open Blade.Joint (ContinuousAtPoints Corner)
open Development Development.Reader
open Growth (Patch)
open Deform (Gap Slow)
variable {ι α : Type} [Fintype α] {P : Patch ι α}
    {D : Diagram P} {p q : α → Point} {f g : ι → Face}
    {Q : ι → ℝ → Placement} {A F B δ c M v : ℝ}

structure Sweep (P : Patch ι α) (p : α → Point) (Q : ι → ℝ → Placement) (S t d : ℝ) where
  E : Placement
  y : α → Point
  kind : ι → Layer
  offset : 0 < S
  thick : 0 < t
  margin : 0 < d
  line : ∀ i x, x ∈ P.corners i → fits S t (kind i) (y x)
  arrival : ∀ i x, x ∈ P.corners i → (Q i 2).f (p x) = E.f (y x)
  start : Gap (range P.corners) y d
  stop : Gap (range P.corners) (positions S t y 2) d

namespace Sweep
variable (H : Sweep P p Q S t d)
include H

theorem chart : covered S t (range P.corners) H.y := by
  rintro _ ⟨i,rfl⟩
  exact ⟨H.kind i,H.line i⟩

def motion (H : Sweep P p Q S t d) (i : ι) (w : ℝ) :=
  if w ≤ 2 then Q i w else
    Attach.compose (carry H.E S t (H.kind i) (w-2)) (Q i 2)

theorem active (i : ι) (a : Point) (w : ℝ) :
    (H.motion i w).f a = if w ≤ 2 then (Q i w).f a else
      (carry H.E S t (H.kind i) (w-2)).f ((Q i 2).f a) := by
  unfold motion
  split <;> rfl

theorem moving (r : ∀ i, ContinuousAtPoints (Q i)) (i : ι) :
    ContinuousAtPoints (H.motion i) := by
  intro a
  simp only [H.active]
  refine Continuous.if_le (r i a)
    ((carry_cont H.E H.offset t (H.kind i) ((Q i 2).f a)).comp
      (show Continuous (fun w : ℝ => w-2) by fun_prop)) continuous_id continuous_const ?_
  intro w e
  change w = 2 at e
  rw [e,sub_self,carry_zero]

theorem before (i : ι) (a : u ≤ 2) : H.motion i u = Q i u := ite_eq_left a

theorem reaches (i : ι) (x : α) (r : x ∈ P.corners i) (b : 2 < u) :
    (H.motion i u).f (p x) = world H.E S t H.y (u-2) x := by
  rw [H.active,ite_eq_right b.not_ge,H.arrival i x r,carry_at H.E H.offset H.thick (H.line i x r)]
  rfl

theorem course (a : Rows D p f)
    (m : ∀ i, ContinuousAtPoints (Q i)) (z : ∀ i r, (Q i 0).f r = r)
    (bond : ∀ i, i ≠ P.root → ∀ w ≤ (2:ℝ), ∀ x, x ∈ P.corners i ∩ P.corners (P.parent i) →
      (Q (P.parent i) w).f (p x) = (Q i w).f (p x)) :
    Course a.linkage 0 H.motion := by
  apply a.course (H.moving m)
  · intro i r
    rw [H.before i (by norm_num : (0:ℝ) ≤ 2),z]
  intro i j w x hx
  rcases le_or_gt w 2 with l|l
  · rw [H.before _ l,H.before _ l]
    exact bond i j w l x hx
  rw [H.reaches _ x hx.2 l,H.reaches _ x hx.1 l]

theorem clearance (D : Diagram P) (v : 2 < u) (y : u ≤ 4) :
    Distinct P D.home p H.motion u (d/6) := by
  have e : Drive.positions (fun i => H.motion i u) D.home p = world H.E S t H.y (u-2) :=
    funext fun j => H.reaches _ _ (D.uses j).choose_spec v
  rw [Distinct,e]
  exact world_gap H.E H.offset H.thick H.chart H.margin H.start H.stop
    ⟨by linarith only [v],by linarith only [y]⟩

theorem final_angle (a : Rows D p f) : Drive.Flat a.linkage H.motion (4:ℝ) := by
  let v : Point := (0,1,0)
  let n := H.E.f v - H.E.f 0
  have eq (w : Point) : Spine.ip n (H.E.f w - H.E.f 0) = w.2.1 := by
    have r : Spine.ip n (H.E.f w - H.E.f 0) = Spine.ip (v-0) (w-0) := H.E.polarized v w 0
    rw [r]; simp [v,Spine.ip]
  have nz : 0 < Spine.sq n := by
    change 0 < Spine.ip n (H.E.f v - H.E.f 0)
    rw [eq]; norm_num [v]
  refine a.flat (Q:=H.motion) (r:=world H.E S t H.y 2) (t:=4) ?_
    (world_gap H.E H.offset H.thick H.chart H.margin H.start H.stop ⟨by norm_num,le_rfl⟩)
    (div_pos H.margin (by norm_num)) n (Spine.ip n (H.E.f 0)) nz ?_
  · intro i x m
    rw [H.reaches i x m (by norm_num : (2:ℝ) < 4),show (4:ℝ)-2 = 2 by norm_num]
  intro x
  have k := eq (positions S t H.y 2 x)
  have j := finishes H.thick (usable (H.line _ x (D.uses x).choose_spec))
  apply sub_eq_zero.mp
  rw [show ∀ u v : Point, Spine.ip n u - Spine.ip n v = Spine.ip n (u-v) by
    intros; simp [Spine.ip]; ring]
  exact k.trans j

#print axioms clearance
#print axioms final_angle
end Sweep
end TriangleTree.Book.BridgeMotion
