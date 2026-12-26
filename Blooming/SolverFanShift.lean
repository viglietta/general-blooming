import SolverFanDeflect

noncomputable section
namespace TriangleTree.Blade
open SaddleMount.DividerSolve Scale Crossing
variable {m : ℕ} {C D : Chain m} {b : Bool} {r T u H w : ℝ}

def Pose.loss (P : Pose m) (T u w : ℝ) (i : Fin m) :=
  mean w (P.prefix T u i.castSucc) (P.prefix T u i.succ)

theorem Chain.shift (g : Isometric C.pose D.pose) (plane : Planar D.pose)
    (small : D.pose.rays.fan.span m ≤ 1)
    (hu : |u| ≤ 2) (large : 1 ≤ H) (axes : C.pose.axes b r H)
    (i : Fin m) (l : C.pose.regime D.pose r T u H i.castSucc)
    (h : C.pose.regime D.pose r T u H i.succ)
    (s : Sample) (z : Vec)
    (d : Blend r H (s.weights z).b (1-(s.weights z).a-(s.weights z).b) w) :
    ∃ X, Ribbon r H (C.pose.loss T u w i) X ∧
      s.point z (C.face i.succ) =
        s.point z (C.pose.referenceFace D.pose i) + orient b X := by
  obtain ⟨x,x'⟩ := g.toRigid.deflection (i:=i.castSucc) (b:=b) (plane.reference small) l small hu large axes
  obtain ⟨y,y'⟩ := g.toRigid.deflection (i:=i.succ) (b:=b) (plane.reference small) h small hu large axes
  rw [C.measured D b i]
  exact sample_shift _ b s z d l.pos.le l.small x y x' y'

theorem Pose.loss_bounds (P : Pose m) (i : Fin m)
    (a : 0 ≤ w) (d : w ≤ 1) (p : 0 ≤ T) (q : 0 ≤ u) :
    0 ≤ P.loss T u w i ∧ P.loss T u w i ≤ u*P.rays.fan.energy T m :=
  mean_bounds a d
    (mul_nonneg q (P.rays.fan.energy_pos p _))
    (mul_nonneg q (P.rays.fan.energy_pos p _))
    (mul_le_mul_of_nonneg_left (P.rays.fan.energy_mono p (Nat.le_of_lt_succ i.castSucc.isLt)) q)
    (mul_le_mul_of_nonneg_left (P.rays.fan.energy_mono p (Nat.le_of_lt_succ i.succ.isLt)) q)

theorem Pose.terminal (P : Pose m) (i : Fin m) (last : i.succ.val = m) {δ : ℝ}
    (d : w ≤ 1) (p : 0 ≤ T) (q : 0 ≤ u) (a : 0 < δ) (e : P.cost T δ = 10000) :
    w * (u * (10000*δ)) ≤ P.loss T u w i := by
  rw [loss,mean,Pose.prefix,Pose.prefix,last,P.cost_boundary a e]
  exact le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr d) (mul_nonneg q (P.rays.fan.energy_pos p _)))

#print axioms Chain.shift
#print axioms Pose.terminal
#print axioms Moving.cost
#print axioms Isometric.pivot
#print axioms Pose.placement
end TriangleTree.Blade
