import SolverFanHead
import SolverFanProjected
import SolverFanTilt

noncomputable section
namespace TriangleTree.Blade
open Scale
variable {m : ℕ} {Q : Pose m} {b : Bool} {r u D C H : ℝ}

structure Normal (v : SaddleKin.V) (r D H : ℝ) : Prop where
  forward : 0 ≤ v.x
  transverse : Bound r 27 D v.y
  tilted : Bound r 10 D v.z
  short : Bound r 20 H v.z

theorem Projected.axes (a : Projected Q b r u D C H)
    (w : Normal (signed b Q.frame.b) r D H) : Q.axes b r H := by
  have t := one_div_pos.mpr (pow_pos a.pos 40)
  obtain ⟨pe,x,z⟩ := head_bounds (a.reach 0 (Nat.zero_le m)) t
  have ue := (signed_sq b Q.frame.e).trans Q.frame.unit_e
  have ub := (signed_sq b Q.frame.b).trans Q.frame.unit_b
  have un := (signed_sq b Q.frame.n).trans Q.frame.unit_n
  obtain ⟨ex,ey,ez⟩ := unit_bound ue
  have bx := (unit_bound ub).1
  refine ⟨ex,ey,ez,(unit_bound un).1,?_,?_,bx,?_,w.short⟩
  · rw [Q.frame.signed_n]
    exact normal_y bx ex z w.tilted a.large a.lengths a.pos.le
  · rw [Q.frame.signed_n]
    exact normal_z ub ue w.forward pe
      (x.weaken (by decide) a.pos.le a.small)
      (z.weaken (by decide) a.pos.le a.small)
      (w.transverse.weaken (by decide) a.pos.le a.small)
      (w.tilted.weaken (by decide) a.pos.le a.small)
      a.large a.lengths a.pos.le
  · have l : D ≤ H := by linarith only [a.lengths,sq_nonneg D]
    exact ⟨w.transverse.pos.trans l,w.transverse.size.trans
      (mul_le_mul_of_nonneg_right l (pow_nonneg a.pos.le _))⟩

#print axioms Projected.axes
end TriangleTree.Blade

namespace TriangleTree.Blade
open SaddleKin (V alpha)
open Scale
variable {r H a t : ℝ}

private theorem weaken_constant {i : ℕ} {x A B : ℝ} (z : Bound r i A x)
    (h : A ≤ B) (p : 0 ≤ r) : Bound r i B x :=
  ⟨z.pos.trans h,z.size.trans (mul_le_mul_of_nonneg_right h (pow_nonneg p i))⟩

theorem alpha_bound (p : 0 ≤ r) (s : r ≤ 1)
    (q : Bound r 19 2 a) (d : Bound r 39 2 t) :
    Bound r 27 10 (alpha a (r^10) t) := by
  have f : Bound r 10 1 (r^10) :=
    Bound.of_pos zero_le_one (pow_nonneg p _) (by rw [one_mul])
  have k := q.mul f
  have one := Bound.const r (show |(1:ℝ)| ≤ 1 by norm_num)
  have b := (one.sub (k.weaken (by decide : 0 ≤ 19+10) p s)).mul d
  exact weaken_constant ((b.weaken (j:=27) (by decide) p s).add
    (k.weaken (j:=27) (by decide) p s)) (by norm_num) p

private theorem signed_factor {i : ℕ} {k q x : ℝ}
    (a : |k| ≤ 1) (u : Bound r i q x) : Bound r i q (k * -x) := by
  refine ⟨u.pos,?_⟩
  rw [abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans u.size

theorem Normal.of_direction {d : V} {k : ℝ}
    (p : 0 ≤ r) (s : r ≤ 1) (l : 0 ≤ H)
    (q : |a| ≤ 2*r^19) (u : |a| ≤ H*r^20) (m : |t| ≤ 2*r^39)
    (h : 0 < k) (unit : SaddleKin.sq d = 1)
    (dir : d = SaddleKin.sm k ⟨1,-alpha a (r^10) t,-a⟩) : Normal d r 10 H := by
  have g := (unit_bound unit).1
  rw [dir] at g ⊢
  have x : |k| ≤ 1 := by simpa only [SaddleKin.sm,mul_one] using g
  have b : Bound r 19 2 a := ⟨by norm_num,q⟩
  refine ⟨(mul_pos h one_pos).le,
    signed_factor x (alpha_bound p s b ⟨by norm_num,m⟩),
    signed_factor x ?_, signed_factor x ⟨l,u⟩⟩
  exact weaken_constant (b.weaken (j:=10) (by decide) p s) (by norm_num) p

end TriangleTree.Blade
