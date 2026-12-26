import SolverBookTrack
import SolverBookLift

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin

variable {r : ℝ} {n i : ℕ}

def tangent (r : ℝ) (i : ℕ) := 2*r^20*((i:ℝ)+1)

theorem bounds (S : Space r n) (h : i < n) : |(i:ℝ)+1| ≤ 1/r := by
  rw [abs_of_pos (by positivity : 0 < (i:ℝ)+1)]
  exact (show (i:ℝ)+1 ≤ n by exact_mod_cast h).trans S.fits

theorem denominator (S : Space r n) (h : i < n) :
    3/4 ≤ D (tangent r i) (r^10) := by
  have a := SaddleMount.GuardChord.tangent_bound S.toSmall (bounds S h)
  have b := SaddleMount.Pair.abs_prod a (abs_of_pos (pow_pos S.pos 10)).le
  rw [show 2*r^19*r^10 = 2*r^29 by ring] at b
  unfold D tangent
  linarith only [S.drop 29 0,(abs_le.mp b).2]

theorem sign (d : Side) : (d.base 1)*(d.base 1) = 1 := by cases d <;> norm_num [Side.base]

theorem on_line (S : Space r n) (h : i < n) (d : Side) (k : ℝ) (p : V) :
    (d.plane ((i:ℝ)+1) (tangent r i) (r^10) k p ∧ Q (1/r^3) (r^10) p = 0) ↔
      p = d.hinge (1/r^3) (r^10) (interceptAt r (d.base 1) i) k (d.Y p) := by
  have e : D (tangent r i) (r^10) ≠ 0 := by linarith only [denominator S h]
  cases d
  · simpa only [Side.plane,Side.hinge,Side.Y,Side.base,interceptAt,tangent,one_mul] using
      (left_axis (i:=(i:ℝ)+1) (M:=1/r^3) (A:=k) (p:=p) e)
  simpa only [Side.plane,Side.hinge,Side.Y,Side.base,interceptAt,tangent,neg_one_mul] using
    (right_axis (i:=(i:ℝ)+1) (M:=1/r^3) (A:=k) (p:=p) e)

variable {E : Type} [Fintype E] (G : Incidence E n)
theorem ends_on_plane (S : Space r n) (d : Side) (h : i < n) :
    let C := G.track S (sign d)
    let P := d.plane ((i:ℝ)+1) (tangent r i) (r^10) (C.slope i/reach r)
    P (vertex C d r i) ∧ P (vertex C d r (i+1)) := by
  intro C P
  constructor
  · refine ((on_line S h d (C.slope i/reach r) _).mpr ?_).1
    rw [vertex,transverse]
    exact edge_start C d S.pos h
  refine ((on_line S h d (C.slope i/reach r) _).mpr ?_).1
  rw [vertex,transverse]
  exact edge_stop C d S.pos h

#print axioms on_line
#print axioms ends_on_plane
end TriangleTree.Book.Attach
