import SolverFanShiftFrame
import SolverWingLimits

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open SaddleKin (V coords)
open Crossing (transport Faithful)
open Crossing.Budget
open Error (Close)
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {ι : Type} {a b A B : ι → Face} {r ε : ℝ}
    {e f : Entry a} {p : Point} {d o : V} {z : FreeNet.Spin}

private theorem doubled (h : SaddleMount.Pair.Small r) {s t : ℝ}
    (d : 1 ≤ |s-t|) (b : |s| ≤ arm r) :
    let a := r^100 + r^100
    Error.slope s t (a+a) ≤ 1/4 ∧ Error.allowance s t (a+a) (window r) ≤ toll r := by
  have p := h.pos
  have e := pow_pos p 100
  let a := r^100+r^100
  have w : Error.slope s t (a+a) ≤ 8*r^100 := by
    rw [Error.slope,div_le_iff₀ (one_pos.trans_le d)]
    unfold a
    apply le_trans (b:=8*r^100) (by linarith)
    exact le_mul_of_one_le_right (by positivity) d
  refine ⟨by linarith only [w,h.drop 100 0],?_⟩
  have z : 0 ≤ |s|+5*window r := by unfold window; positivity
  have f := mul_le_mul_of_nonneg_left w z
  have g := mul_le_mul_of_nonneg_right b e.le
  unfold arm at g
  unfold window at f
  rw [show 1/r^42*r^100 = r^58 by field_simp] at g
  rw [show (|s|+5*(1/r^44))*(8*r^100) = 8*(|s| *r^100)+40*r^56 by
    field_simp; ring] at f
  unfold Error.allowance toll window
  unfold a at f
  linarith only [f,g,h.drop 100 55,h.drop 58 55,h.drop 56 55,pow_pos p 55]

namespace Shift
variable {q : Point} (s : Shift a b A B r)
include s

theorem live (h : SaddleMount.Pair.Small r) (k : Axis r d o p q)
    (left : CloseShared b e f p (r^100)) (right : CloseShared b e f q (r^100))
    (valid : FreeNet.Spin.valid d z)
    (init : ∀ y, f.start.f (coords y) = e.start.f (coords (FreeNet.turnAt d z o y))) :
    NearJoint B (e.adjust A) (f.adjust A) d o z (window r) (toll r) := by
  obtain ⟨u,v,rfl,rfl⟩ := k.axis
  have L := mark_lower k.sep
  have ne : u ≠ v := by
    intro eq
    rw [eq,sub_self,abs_zero] at L
    exact one_pos.not_ge L
  exact ⟨k.direction,valid,init,u,v,r^100+r^100,ne,s.corners left,s.corners right,
    doubled h L (mark_upper h k.origin k.first)⟩

theorem still (h : SaddleMount.Pair.Small r) (k : Axis r d o p q)
    (left : CloseShared b e f p (r^100)) (right : CloseShared b e f q (r^100))
    (home : e.start = f.start) :
    NearJoint B (e.adjust A) (f.adjust A) d o (0,0) (window r) (toll r) :=
  s.live h k left right (by simp [FreeNet.Spin.valid])
    (k.still h le_rfl home left right).origin

#print axioms live
end Shift
end TriangleTree.Blade.Joint
