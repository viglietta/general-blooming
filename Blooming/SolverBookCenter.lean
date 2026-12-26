import SolverBookAngle
import SolverWingGaugeRead

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

open TriangleTree.Crossing (unit Center)
open FreeNet
open SaddleShell (Placement)
open TriangleTree.Blade.Joint (ContinuousAtPoints)

def spin (θ : ℝ) : Spin := (sin θ,1-cos θ)

theorem spin_valid (h : Backbone r a b) (θ : ℝ) :
    Spin.valid (direction a b) (spin θ) := by
  simp only [Spin.valid,spin,h.unit]
  linarith only [sin_sq_add_cos_sq θ]

theorem moment_bound (h : Backbone r a b) : moment a b ≤ 3*reach r := by
  have e := Lever.box h.unit
  have w : |a.y| ≤ 2*reach r := by
    rw [h.ay,abs_le]
    constructor <;> linarith only [reach_pos h.pos]
  unfold moment
  linarith only [abs_le.mp (Pair.abs_prod e.x w),abs_le.mp (Pair.abs_prod e.y h.ax),reach_pos h.pos]

theorem normalized (h : Backbone r a b) (f : Fine r θ) (g : 0 < sin θ) :
    0 < moment a b * sin θ / TriangleTree.Crossing.unit r ∧ moment a b * sin θ / TriangleTree.Crossing.unit r < 1 := by
  have p := h.pos
  have m : 0 < TriangleTree.Crossing.unit r := by unfold TriangleTree.Crossing.unit; positivity
  have z := mul_le_mul (moment_bound h) ((le_abs_self _).trans f.1)
    g.le (by have := reach_pos p; positivity)
  rw [show 3*reach r*r^90 = 3*r^50 by unfold reach; field_simp] at z
  refine ⟨div_pos (mul_pos h.arm_pos g) m,(div_lt_iff₀ m).mpr ?_⟩
  unfold TriangleTree.Crossing.unit
  linarith only [z,h.drop 50 45,_root_.pow_pos p 45]

open Comparisons Comparisons.Wing
variable {k : ℕ} {I : SingleCut.Instance k}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {X : Type} [TopologicalSpace X] {E G : X → Placement} {s : X} {l u t : ℝ}

def center_of_turn (ec : ContinuousAtPoints E) (gc : ContinuousAtPoints G)
    (v : l < u)
    (left : ∀ x, (E x).f (coords (rim I S T l)) = (G x).f (coords (rim I S T l)))
    (right : ∀ x, (E x).f (coords (rim I S T u)) = (G x).f (coords (rim I S T u)))
    (g : 0 < t) (m : t ≤ r^140)
    (init : ∀ q, (G s).f (coords q) =
      (E s).f (coords (turn (sub (footR I T) (footL I S)) (footL I S) t q))) :
    Center I S T E G s l u := by
  let θ := startAngle (footL I S) (footR I T) t
  have h := binding I S T
  have a := chart_ok h g m
  have b := normalized h a.2.2.1
    (sin_pos_of_pos_of_lt_pi a.1 (a.2.1.trans_lt (half_lt_self pi_pos)))
  refine ⟨spin θ,spin_valid h θ,?_,b.1.le,b.2.le,ec,gc,v,left,right,?_⟩
  · change 0 ≤ 1-(1-cos θ)
    rw [sub_sub_cancel]
    exact a.2.2.1.2
  intro q
  rw [init,← chart_move h g m]
  rfl

#print axioms center_of_turn
end TriangleTree.Book.Clear
