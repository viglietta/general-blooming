import SolverWingPoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

structure Pair where
  L : Sample
  R : Sample
  a : Face
  b : Face
  lateral : ℝ
  vertical : ℝ
  target : ℝ
  width : 0 < lateral
  depth : 0 < vertical

namespace Pair
variable (p : Pair)

def check (x : Vec) : Vec :=
  let a := p.L.point x p.a
  let b := p.R.point x p.b
  ![(a.2.1-b.2.1)/p.lateral,(b.1-a.1)/p.lateral,
    (a.2.2-p.target)/p.vertical,(p.target-b.2.2)/p.vertical]

theorem mix (X Y : Vec) (t : ℝ) :
    p.check (X+t • Y) = p.check X + t • (p.check Y - p.check 0) := by
  funext i
  fin_cases i <;> simp [check,Sample.mix,div_eq_mul_inv] <;> ring

def residual : Vec →ᵃ[ℝ] Vec where
  toFun := p.check
  linear := {
    toFun := fun X => p.check X - p.check 0
    map_add' := by
      intro X Y
      have e := p.mix X Y 1
      rw [one_smul,one_smul] at e
      rw [e]
      abel
    map_smul' := by
      intro a X
      have e := p.mix 0 X a
      rw [zero_add] at e
      simp [e] }
  map_vadd' := by
    intro X Y
    have e := p.mix X Y 1
    rw [one_smul,one_smul] at e
    change p.check (Y+X) = (p.check Y - p.check 0) + p.check X
    rw [add_comm Y X,e,add_comm]

theorem coincide {x : Vec} (h : p.residual x = 0) :
    p.L.point x p.a = p.R.point x p.b ∧ (p.L.point x p.a).2.2 = p.target := by
  let a := p.L.point x p.a
  let b := p.R.point x p.b
  have zero {u v d : ℝ} (e : (u-v)/d = 0) (hd : 0 < d) : u = v :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right hd.ne')
  have u := zero (show (a.2.1-b.2.1)/p.lateral = 0 from congrFun h 0) p.width
  have v := zero (show (b.1-a.1)/p.lateral = 0 from congrFun h 1) p.width
  have f := zero (show (a.2.2-p.target)/p.vertical = 0 from congrFun h 2) p.depth
  have g := zero (show (p.target-b.2.2)/p.vertical = 0 from congrFun h 3) p.depth
  exact ⟨Prod.ext v.symm (Prod.ext u (f.trans g)),f⟩

#print axioms coincide
end Pair
end TriangleTree.Crossing
