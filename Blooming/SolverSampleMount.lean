import SolverWingRemote
import SolverSampleArea

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach

def front (d : Side) (i : ℕ) := match d with
  | .left => i
  | .right => i+1

def back (d : Side) (i : ℕ) := match d with
  | .left => i+1
  | .right => i

variable {r : ℝ} {n i : ℕ} {p q : V}
    (C : Balance.Chain n) (d : Side) (s : SaddleMount.Pair.Small r) (u : i < n)

theorem front_edge (d : Side) (i : ℕ) : front d i = i ∨ front d i = i+1 := by
  cases d <;> simp [front]

theorem back_edge (d : Side) (i : ℕ) : back d i = i ∨ back d i = i+1 := by
  cases d <;> simp [back]

include s u

theorem vertex_eq {j : ℕ} (a : j = i ∨ j = i+1) :
    vertex C d r j = hinge d r (C.line i) (C.slope i / reach r) (travel r (C.time j)) := by
  rcases a with rfl|rfl
  · exact edge_start C d s.pos u
  exact edge_stop C d s.pos u

theorem orientation :
    d.base 1 * (travel r (C.time (back d i)) - travel r (C.time (front d i))) < 0 := by
  have e := strict C d s.pos (Nat.lt_succ_self i) u
  rw [vertex,vertex,transverse,transverse] at e
  cases d <;> simp only [Side.base,front,back] <;> linarith only [e]

theorem range :
    -(11/10)*reach r ≤ travel r (C.time (front d i)) ∧
      travel r (C.time (front d i)) ≤ -(9/10)*reach r := by
  have e := times C (show front d i ≤ n by have := front_edge d i; omega)
  simpa only [add_zero,travel,Book.Attach.reach,SaddleMount.GuardChord.reach] using
    SaddleMount.GuardChord.attachment_range s
      e.1 (by linarith only [e.2]) (by norm_num : |(0:ℝ)| ≤ 1/2)

theorem mounted_root (h : Rail r (C.line i) (C.slope i / reach r)) (a : Inside d r p) :
    0 < area d (vertex C d r (front d i)) (vertex C d r (back d i)) p := by
  rw [vertex_eq C d s u (front_edge d i),vertex_eq C d s u (back_edge d i)]
  exact root_pos h (orientation C d s u) a

theorem mounted_ray (h : Rail r (C.line i) (C.slope i / reach r)) (a : Inside d r p)
    (t : d.Y p < d.Y q) (z : d.base p.z < d.base q.z) :
    0 < area d (vertex C d r (front d i)) p q := by
  rw [vertex_eq C d s u (front_edge d i)]
  exact ray_pos h (range C d s u).1 (range C d s u).2 a t z

#print axioms mounted_root
#print axioms mounted_ray

end TriangleTree.FanSample
