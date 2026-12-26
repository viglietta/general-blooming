import SolverWingMarks
import SolverSampleAssemble
import SolverBookCone

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint.Error (Close norm_coords)
open SaddleShell (Point)
open SaddleKin (coords V Side)
open Book.Attach (reach reach_pos reach_large vertex travel)
open Book.Clear (Cone)
open FanSample.Junction (Surface track image)
open FreeNet.Distributed.Twelve (Space)
namespace Budget
variable {r : ℝ} {d : Side} {p o : V} {n i : ℕ} {E : Type} [Fintype E]

open FanSample (front front_edge center)
open Book.Attach (Incidence)
variable {u m : ℕ}

theorem fan_length (G : Incidence E n) (S : Space r n) (d : Side) (h : i < n)
    (L : FanSample.Strip u) (ok : ∀ j, FanSample.Fits (L.profile j))
    (w : ∀ j, |center (L.station j)| ≤ 1/r) (len : m+1 = 2*u) (j : Fin (m+1)) :
    let C := FanSample.assemble G S d h L ok w len
    1 ≤ Book.Spine.sq (coords (C.apex) - coords (C.sample j)) := by
  let C := FanSample.assemble G S d h L ok w len
  have t : 0 < d.Y (C.sample j) :=
    (L.inside (a:=FanSample.Junction.value (track G S d) r i) d S.toSmall
      (Book.Attach.bounds S h) w ok (Fin.cast len j)).ahead
  have a : d.Y C.apex = travel r ((track G S d).time (front d i)) :=
    Book.Attach.transverse _ _ _ _
  have e := front_edge d i
  have l := (times (track G S d) (i:=front d i) (by omega)).1
  have z := (reach_large S.toSmall).2.1
  have b : 1 ≤ reach r := by
    linarith only [z,(reach_large S.toSmall).1,show 6/r = 6*(1/r) by ring]
  have g := one_le_mul_of_one_le_of_one_le b l
  have lt : 1 ≤ d.Y (C.sample j) - d.Y C.apex := by
    rw [a,travel]
    linarith only [g,t]
  have flip (a b : Point) : Book.Spine.sq (a-b) = Book.Spine.sq (b-a) := by
    rw [Book.Spine.square,Book.Spine.square]
    unfold SaddleShell.sqDist
    ring
  change 1 ≤ Book.Spine.sq (coords C.apex - coords (C.sample j))
  rw [flip]
  exact spread d lt

#print axioms fan_length
end Budget
end TriangleTree.Crossing
