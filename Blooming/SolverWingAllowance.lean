import SolverWingSurvey
import SolverWingRobust

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000
open SaddleMount.DividerPose
open SaddleShell (Placement)
open FanSample (center)

namespace Chart
variable (c d : Chart) {H : ℝ} (m : MotionData c.r H) (n : MotionData d.r H)
  (h : 0 < c.headroom) (k : 0 < d.headroom)
  (P Q : Placement) (l w ξ : ℝ)

variable {c d m n h k P Q l w ξ} {ε σ u v : ℝ}

theorem probe_tiny (u : Aperture (c.window h) c.r c.Z l) (i j : Fin 4) :
    (c.probe h i j l).Tiny := by
  intro x f
  have g (t : Fin 4) : |x t| ≤ 1 := (f t).trans (by norm_num)
  exact (u.weight (g i) (g j)).trans (by linarith only [u.scale.drop 74 0])

theorem allowance {r Z : ℝ} (t : Tolerance r H Z ε) :
    690*r^47 ≤ r^26*ε ∧ 690*r^47 ≤ Z*ε := by
  have s : r ≤ ε := by
    linarith only [t.available,mul_le_mul_of_nonneg_right t.cost t.pos.le,t.pos]
  have u : r^45 ≤ r^26 := t.mono (show 26 ≤ 45 by decide)
  have v : r^45 ≤ Z := by linarith only [t.lower,pow_pos t.pos 45]
  have a : 690*r^47 ≤ r^45*ε := by
    linarith only [t.drop 47 46,mul_le_mul_of_nonneg_left s (pow_pos t.pos 45).le,pow_pos t.pos 46]
  exact ⟨a.trans (mul_le_mul_of_nonneg_right u t.nonnegative),
    a.trans (mul_le_mul_of_nonneg_right v t.nonnegative)⟩

theorem robust (small : ε ≤ 1/24) {α : Type} {f : α → Face} {i j : α} (r : Opposite c d)
    (a : c.Test m h d.t d.a σ u l ε) (b : d.Test n k c.t c.a σ v w ε)
    (p : Support c.r σ (center c.i) (center c.j) u c.Z ε P)
    (q : Support d.r σ (center d.j) (center d.i) v d.Z ε Q)
    (s : c.Z*l-m.amount (c.window h)+σ*u = ξ)
    (t : -d.Z*w+n.amount (d.window k)+σ*v = ξ)
    (A : NearFace (c.r^47) (c.moving m d.t false P) (f i))
    (B : NearFace (c.r^47) (d.moving n c.t true Q) (f j)) (ne : i ≠ j) :
    Witness f ε l w (c.r^44*c.p.height c.t/c.Z) (d.r^44*d.p.height d.t/d.Z) := by
  let z := paired c d m n h k P Q l w ξ
  have Z : z.Precise ε := joint r a b p q s t
  have v : Pair.Shift z (f i) (f j) (c.r^47) ε :=
    ⟨Z,small,(allowance a.tol).1,(allowance a.tol).2,
      probe_tiny a.view 0 2,probe_tiny b.view 1 3,A,B⟩
  exact v.witness ne

#print axioms robust
end Chart
end TriangleTree.Crossing
