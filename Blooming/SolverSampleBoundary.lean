import SolverSampleConvex

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach

variable {r : ℝ} {n i m u : ℕ}

theorem back_ray (C : Balance.Chain n) (d : Side) (s : SaddleMount.Pair.Small r)
    (h : i < n) (e : Rail r (C.line i) (C.slope i / reach r)) {p q : V}
    (a : Inside d r p) (t : d.Y p < d.Y q) (z : d.base p.z < d.base q.z) :
    0 < area d (vertex C d r (back d i)) p q := by
  have b := times C (show back d i ≤ n by have := back_edge d i; omega)
  have l : -(11/10)*reach r ≤ travel r (C.time (back d i)) ∧
      travel r (C.time (back d i)) ≤ -(9/10)*reach r := by
    simpa only [add_zero,travel,Book.Attach.reach,SaddleMount.GuardChord.reach] using
      SaddleMount.GuardChord.attachment_range s
        b.1 (by linarith only [b.2]) (by norm_num : |(0:ℝ)| ≤ 1/2)
  rw [vertex_eq C d s h (back_edge d i)]
  exact ray_pos e l.1 l.2 a t z

theorem boundary_order {E : Type} [Fintype E] (G : Incidence E n)
    (S : Space r n) (d : Side) (h : i < n)
    (L : Strip u) (ok : ∀ j, Fits (L.profile j))
    (w : ∀ j, |center (L.station j)| ≤ 1/r) (len : m+1 = 2*u) :
    cyclic d (assemble G S d h L ok w len).corners := by
  let C := G.track S (sign d)
  let a := C.slope i / reach r
  refine (assemble G S d h L ok w len).convex ?_ ?_
  · intro x y z l t
    exact L.convex d i a S.toSmall ok (Fin.cast len x) (Fin.cast len y) (Fin.cast len z) l t
  intro x y l
  have t : Fin.cast len x < Fin.cast len y := l
  exact back_ray C d S.toSmall h (track_rail G S d h)
    (L.inside d S.toSmall (bounds S h) w ok (Fin.cast len x))
    (L.along_strict d i a S.toSmall ok t)
    (L.height_strict d i a S.toSmall ok t)

#print axioms boundary_order

end TriangleTree.FanSample
