import SolverWingBudget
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

theorem radius_three (h : SaddleMount.Pair.Small r) {p : Point}
    (x : |p.1| ≤ 3 * reach r) (y : |p.2.1| ≤ 3 * reach r)
    (z : |p.2.2| ≤ 3 * reach r) : Close p (radius r) := by
  have pos := h.pos
  have q : 6*reach r ≤ radius r := by
    unfold reach radius
    field_simp
    linarith only [h.tiny]
  have square {t : ℝ} (a : |t| ≤ 3 * reach r) : t^2 ≤ (3*reach r)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  apply Blade.Joint.Error.Close.widen (r:=6*reach r) _ q
  refine ⟨by unfold reach; positivity,?_⟩
  rw [norm_coords]
  linarith only [square x,square y,square z,sq_nonneg (reach r)]

theorem cone_in (h : SaddleMount.Pair.Small r)
    (x : |d.X o| ≤ reach r/100) (y : d.Y o = -reach r*(1001/1000))
    (z : |o.z| ≤ reach r) (c : Cone d o p) (u : d.Y p ≤ 2/r) :
    Close (coords p) (radius r) := by
  have l := (reach_large h).2.1
  have k := reach_pos h.pos
  have e : 6/r = 3*(2/r) := by ring
  have a : |d.X p| ≤ 3*reach r := by
    rw [abs_le]
    constructor <;> linarith only [l,k,e,abs_le.mp x,y,abs_le.mp c.width,u]
  have b : |d.Y p| ≤ 3*reach r := by
    rw [abs_le]
    constructor <;> linarith only [l,k,e,y,c.nonneg,u]
  have f : |p.z| ≤ 3*reach r := by
    rw [abs_le]
    constructor <;> linarith only [l,k,e,abs_le.mp z,y,abs_le.mp c.depth,u]
  cases d
  · exact radius_three h a b f
  exact radius_three h b a f

#print axioms cone_in
end Budget
end TriangleTree.Crossing
