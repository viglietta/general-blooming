import SolverWingRadius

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

theorem y_sum (d : Side) (p q : V) (v : ℝ) :
    d.Y (SaddleKin.add (SaddleKin.sm v p) (SaddleKin.sm (1-v) q)) =
      v*d.Y p + (1-v)*d.Y q := by cases d <;> rfl

theorem cap {C : Balance.Chain n} (a : SaddleMount.Pair.Small r)
    (h : i < n) (g : Surface C d r i p) : d.Y p ≤ 2/r := by
  obtain ⟨v,t,R,l,u,w,_,_,f,e⟩ := g.split
  have k : 0 ≤ t := (zero_le_one.trans (times C h.le).1).trans w
  have neg : travel r t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (reach_pos a.pos).le) k
  have b : d.Y R ≤ 1/r := (abs_le.mp f.1).2
  rw [e,y_sum,FanSample.hinge_Y]
  linarith only [mul_nonpos_of_nonneg_of_nonpos l neg,
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u),mul_nonneg l (one_div_pos.mpr a.pos).le,
    (one_div_pos.mpr a.pos),show (2:ℝ)/r = 2*(1/r) by ring]

theorem identity (d o p : V) : SaddleKin.turn d o 0 p = p := by
  ext <;> simp [SaddleKin.turn,SaddleKin.transform,SaddleKin.U,SaddleKin.B,
    SaddleKin.add,SaddleKin.sm,SaddleKin.sub]

variable (G : Book.Attach.Incidence E n) (S : Space r n) (d : Side)

theorem stationed (h : i ≤ n) :
    d.Y (vertex (track G S d) d r i) ≤ 2/r := by
  rw [vertex,Book.Attach.transverse]
  have k := zero_le_one.trans (times (track G S d) h).1
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (reach_pos S.pos).le) k).trans
    (div_nonneg (by norm_num) S.pos.le)

theorem natural_cone (h : i < n) (g : Surface (track G S d) d r i p) :
    Cone d (vertex (track G S d) d r n) p := by
  have e := Book.Clear.blade_cone G S d h g 0
  rw [image,FanSample.roll,identity] at e
  exact e

#print axioms cap
#print axioms natural_cone
end Budget
end TriangleTree.Crossing
