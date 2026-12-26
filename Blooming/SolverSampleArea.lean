import SolverSampleGround
import SolverSampleRates

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open Book.Attach (reach)
open SaddleMount

def area (d : Side) (A B P : V) :=
  (d.Y B - d.Y A) * (d.base P.z - d.base A.z) -
    (d.base B.z - d.base A.z) * (d.Y P - d.Y A)

variable {d : Side} {r I a v w : ℝ} {p q : V}

theorem root_area :
    area d (hinge d r I a v) (hinge d r I a w) p =
      (w-v) * (d.base p.z - roof d r I a (d.Y p)) := by
  simp only [area,hinge_Y,hinge_Z,roof,line]
  ring

theorem root_pos (h : Rail r I a) (orientation : d.base 1 * (w-v) < 0)
    (u : Inside d r p) : 0 < area d (hinge d r I a v) (hinge d r I a w) p := by
  have e := mul_pos_of_neg_of_neg orientation (h.sign u)
  rw [mul_mul_mul_comm,Book.Attach.sign,one_mul] at e
  rwa [root_area]

theorem ray_area :
    area d (hinge d r I a v) p q =
      (d.Y p - v) * (d.base q.z - d.base p.z) +
        (d.Y q - d.Y p) * (roof d r I a v - d.base p.z) := by
  simp only [area,hinge_Y,hinge_Z]
  ring

theorem ray_pos (h : Rail r I a) (l : -(11/10)*reach r ≤ v) (b : v ≤ -(9/10)*reach r)
    (u : Inside d r p) (t : d.Y p < d.Y q) (z : d.base p.z < d.base q.z) :
    0 < area d (hinge d r I a v) p q := by
  have e : 100 ≤ reach r := GuardChord.reach_big h.toSmall
  have g : v < d.Y p := by linarith only [b,e,u.ahead]
  have o : d.base p.z < roof d r I a v := by
    linarith only [h.high (d:=d) l b,(abs_le.mp u.level).2]
  rw [ray_area]
  exact add_pos (mul_pos (sub_pos.mpr g) (sub_pos.mpr z))
    (mul_pos (sub_pos.mpr t) (sub_pos.mpr o))

#print axioms root_pos
#print axioms ray_pos

end TriangleTree.FanSample
