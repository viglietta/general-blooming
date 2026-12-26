import StripTopologyJunction
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open SaddleMount.EffectivePlane (Plane lift cross det lift_dot)
open SaddleMount.ExplicitNormal (dot dot_scale dot_sub dot_comm)
open SaddleMount.Strip (value)


theorem annihilate {u v a z : Vec} (e : dot (cross u v) a ≠ 0)
    (tu : dot u z = 0) (tv : dot v z = 0) (ta : dot a z = 0) : z = 0 := by
  have h : dot (cross u v) a • z =
      dot u z • cross v a + dot v z • cross a u + dot a z • cross u v := by
    ext <;> simp [dot,cross] <;> ring
  rw [tu,tv,ta,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left e

theorem positive {p q r a : Vec} {c d : Plane}
    (e : dot (cross (q-p) (r-p)) a ≠ 0)
    (u : value p c = 0) (v : value q c = 0) (w : value r c < 0) (t : dot a c.1 = 0)
    (i : value p d = 0) (j : value q d = 0) (k : value r d < 0) (l : dot a d.1 = 0) :
    ∃ z : ℚ, 0 < z ∧ d = z • c := by
  let z := value r d / value r c
  have h : dot (r-p) d.1 = z * dot (r-p) c.1 := by
    rw [←val_diff,←val_diff,i,u,sub_zero,sub_zero,show z = value r d / value r c from rfl,div_mul_cancel₀ _ w.ne]
  have g : d.1 = z • c.1 := by
    apply sub_eq_zero.mp
    have f (x : Vec) : dot x (d.1-z • c.1) = dot x d.1 - z * dot x c.1 := by
      rw [dot_comm,dot_sub,dot_scale,dot_comm x,dot_comm x]
    apply annihilate e
    · rw [f,←val_diff,←val_diff,u,v,i,j];ring
    · rw [f,h,sub_self]
    rw [f,t,l,mul_zero,sub_zero]
  refine ⟨z,div_pos_of_neg_of_neg k w,Prod.ext g ?_⟩
  change d.2 = z*c.2
  rw [←sub_eq_zero.mp i,←sub_eq_zero.mp u,g,dot_comm,dot_scale,dot_comm]

theorem line {A : DividerSpine.Sheet} {a b c d : Point} {p q r u : Vec} {z : Plane}
    (i : lift p = A.world a) (j : lift q = A.world b) (k : lift r = A.world c)
    (g : turn a b c ≠ 0) (h : turn a b d = 0)
    (l : lift u = A.world d)
    (hp : value p z = 0) (hq : value q z = 0) : value u z = 0 := by
  have f {x : Vec} {b : Point} (w : lift x = A.world b) :
      SaddleMount.EffectivePlane.inner (A.world b-A.world a) (lift z.1) = (value x z:ℝ) := by
    rw [←w,←i,show value x z = dot (x-p) z.1 by rw [←val_diff,hp,sub_zero],←lift_dot]
    simp [lift]
  have e := world_form A z a b c d
  rw [f l,f k,f j,h,hq,Rat.cast_zero,zero_mul,zero_mul,sub_zero] at e
  exact_mod_cast (mul_eq_zero.mp e).resolve_left g

#print axioms positive
#print axioms line
end PairedInteger.Strip.Topology.Track
end
