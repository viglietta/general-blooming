import SolverWingSurvey
import SolverWingWitness

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 200000

open SaddleMount.DividerPose
open SaddleShell (Placement)
open FanSample (center)

namespace Chart
variable (c d : Chart) {H : ℝ} (m : MotionData c.r H) (n : MotionData d.r H)
  (h : 0 < c.headroom) (k : 0 < d.headroom)
  (P Q : Placement) (l w ξ : ℝ)

variable {c d m n h k P Q l w ξ} {ε σ u v : ℝ}

theorem certify {α : Type} {f : α → Face} {i j : α} (r : Opposite c d)
    (a : c.Test m h d.t d.a σ u l ε) (b : d.Test n k c.t c.a σ v w ε)
    (p : Support c.r σ (center c.i) (center c.j) u c.Z ε P)
    (q : Support d.r σ (center d.j) (center d.i) v d.Z ε Q)
    (s : c.Z*l-m.amount (c.window h)+σ*u = ξ)
    (t : -d.Z*w+n.amount (d.window k)+σ*v = ξ)
    (A : c.moving m d.t false P = f i) (B : d.moving n c.t true Q = f j) (ne : i ≠ j) :
    Witness f ε l w (c.r^44*c.p.height c.t/c.Z) (d.r^44*d.p.height d.t/d.Z) := by
  let z := paired c d m n h k P Q l w ξ
  have Z : z.Precise ε := joint r a b p q s t
  have hl : z.a = f i := A
  have hr : z.b = f j := B
  have W := Pair.witness (p:=z) (P:=f) (i:=i) (j:=j) (ε:=ε) Z hl hr ne
  have zl : z.L.level = l := rfl
  have zr : z.R.level = w := rfl
  have pl : z.L.window.excess = c.r^44*c.p.height c.t/c.Z := rfl
  have pr : z.R.window.excess = d.r^44*d.p.height d.t/d.Z := rfl
  rw [zl,zr,pl,pr] at W
  exact W

#print axioms certify
end Chart
end TriangleTree.Crossing
