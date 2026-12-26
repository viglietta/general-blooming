import SolverSampleShellOrdered
import SolverSampleShellAngle

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Polygon
open SaddlePolygon.Ortho
variable {n : ℕ} (A : Polygon n) (i : Fin (n+1)) (J : Iso)

def dz := (J.f (A.p i)).2-(J.f (A.p (i+1))).2

theorem iso_eq (u : (J.f (A.p i)).1 = 0) (v : (J.f (A.p (i+1))).1 = 0)
    (p : XY) : J.chart.det * turn2 (A.p i) (A.p (i+1)) p = A.dz i J * (J.f p).1 := by
  have h : turn2 (J.f (A.p i)) (J.f (A.p (i+1))) (J.f p) =
      J.chart.det * turn2 (A.p i) (A.p (i+1)) p := J.chart.scale _ _ _
  rw [← h,turn2,u,v,dz]
  ring

theorem dz_sq (u : (J.f (A.p i)).1 = 0) (v : (J.f (A.p (i+1))).1 = 0) :
    A.dz i J ^ 2 = (sign A.clockwise * J.chart.det * A.len i)^2 := by
  have h := J.metric (A.p i) (A.p (i+1))
  rw [d2,d2,u,v,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  have e : sign A.clockwise ^ 2 = 1 := by rw [sq,sign_sq]
  rw [mul_pow,mul_pow,e,J.det_sq,one_mul,one_mul,len,Real.sq_sqrt (by positivity)]
  exact h.trans (by unfold x y; ring)

theorem signed (u : (J.f (A.p i)).1 = 0) (v : (J.f (A.p (i+1))).1 = 0)
    (w : 0 ≤ (J.f (A.p (i-1))).1) (p : XY) :
    (A.normal i 0).slack p.1 p.2 0 = (J.f p).1 := by
  have s : sign A.clockwise ≠ 0 := by cases A.clockwise <;> norm_num [sign]
  have l := mul_ne_zero (mul_ne_zero s J.chart.regular) (A.positive i).ne'
  have base (q : XY) :
      (A.normal i 0).slack q.1 q.2 0 * A.len i =
        sign A.clockwise * turn2 (A.p i) (A.p (i+1)) q := by
    have h := (A.positive i).ne'
    simp only [Side.slack,normal,zero_mul,add_zero,sub_mul,add_mul,
      mul_right_comm (_ / A.len i) _ (A.len i),div_mul_cancel₀ _ h]
    unfold x y turn2
    ring
  have formula (q : XY) :
      (sign A.clockwise * J.chart.det * A.len i) * (A.normal i 0).slack q.1 q.2 0 =
      A.dz i J * (J.f q).1 := by
    rw [← A.iso_eq i J u v q,mul_assoc,mul_comm (A.len i),base]
    linear_combination (J.chart.det * turn2 (A.p i) (A.p (i+1)) q) * sign_sq A.clockwise
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (A.dz_sq i J u v) with e|e
  · have h := formula p
    rw [e] at h
    exact mul_left_cancel₀ l h
  have h := formula (A.p (i-1))
  rw [e,neg_mul,← mul_neg] at h
  have r := mul_left_cancel₀ l h
  exact ((A.strict_slack i (i-1) 0 (A.prior i) (A.separate i)).not_ge
    (r.le.trans (neg_nonpos.mpr w))).elim

#print axioms signed
end Polygon
end TriangleTree.Book.Jacket
