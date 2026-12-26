import SolverFanMeasured

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V)
open Scale Crossing

variable {m : ℕ} (P Q : Pose m)

abbrev Pose.axes (b : Bool) (r H : ℝ) :=
  Axes r H (signed b P.frame.e) (signed b P.frame.n) (signed b P.frame.b)

def Pose.prefix (T u : ℝ) (i : Fin (m+1)) := u*P.rays.fan.energy T i.val

abbrev Pose.regime (r T u H : ℝ) (i : Fin (m+1)) :=
  Regime r T u H (P.rays.r i.val) (Q.rays.fan.span m) (P.rays.fan.energy T m)

variable {P Q} {r T u H : ℝ} {b : Bool} {i : Fin (m+1)}

theorem Rigid.deflection (h : Rigid P Q) (plane : Reference Q)
    (k : P.regime Q r T u H i) (small : Q.rays.fan.span m ≤ 1)
    (hu : |u| ≤ 2) (large : 1 ≤ H) (axes : P.axes b r H) :
    Deflection r H (P.prefix T u i) (P.offset Q b i) ∧
    Bound r 44 (2*10000) (P.prefix T u i) := by
  have g := Scale.movement (p:=P.rays) (q:=Q.rays) (i:=i.val) (m:=m) k h.rays
    (Nat.le_of_lt_succ i.isLt) small plane.flat plane.order hu large
  rw [P.offset_eq Q b i]
  exact ⟨g.world axes k.pos.le k.small,g.loss⟩

end TriangleTree.Blade
