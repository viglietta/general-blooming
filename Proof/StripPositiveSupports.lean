import StripPositiveBlade
import StripSourceSmall

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot step step_pos)
open SaddleMount.ExplicitNormal (dot rotate reflect)
open SaddleKin (V Frame sm sq sub add)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open ShellScale (tiny tiny_anti)
variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ)
open SaddleMount.EffectivePlane (residual)
open Real
open FreeNet.Distributed.DividerSpine (before)

theorem stand_unit (t : DividerTree.Support (groups J)) :
    dot (stand J j t).1 (stand J j t).1 = 1 := by
  rw [stand,carry_dot]
  exact (series_arm J j false).base

theorem march_pre (d : Bool) (i : Fin (groups J)) :
    march J j (before d i) = route (originPlane J j) (series J j d)
      (accuracy J j) i.val i.isLt.le := by
  unfold before
  split
  · rename_i h
    rcases i with ⟨i,hi⟩
    dsimp only at h
    subst i
    simp [march,depth,route,hinges]
  rename_i h
  have e : depth (some (d,(⟨i.val-1,by omega⟩ : Fin (groups J)))) = i.val := by
    simp only [depth]
    omega
  unfold march
  simp only [e,turn]
  rfl

theorem stand_pair (d : Bool) (i : Fin (groups J)) :
    let a := stand J j (before d i)
    let b := stand J j (some (d,i))
    aperture (ray a) (ray b) = included (crease (accuracy J j)) := by
  let k := accuracy J j
  let A := originPlane J j
  let p := series J j d
  have t := series_arm J j d
  have r := SaddleMount.Strip.Source.turn t.base (t.unit i) (t.surface i) (crease_square k)
  have g : stand J j (some (d,i)) = carryPlanes (route A p k i.val i.isLt.le)
      (fresh (crease k) A (p i)) := by
    change carryPlanes (hinges A p (fun _ => crease k) (i.val+1) i.isLt) A = _
    rw [hinges_cons A p _ i.isLt,carryPlanes]
    exact congrArg (carryPlanes (route A p k i.val i.isLt.le))
      (advance_base t.base (t.unit i) (t.surface i) (crease_square k))
  intro a b
  rw [aperture,Frame.flip,show SaddleKin.dot (ray b) (ray a) = (dot b.1 a.1:ℝ) from lift_dot _ _]
  unfold b a
  rw [g,stand,march_pre,carry_dot]
  erw [r.2.2.2.2.1,included]
  congr 1
  push_cast
  rw [←neg_div,neg_sub]

def supportAngle := included (crease (accuracy J j))

theorem stand_angle : SaddleShell.DividerMotion.Initial (supportAngle J j) ∧
    2*π/3 ≤ supportAngle J j ∧ π-supportAngle J j ≤ step j := by
  have h := allowances J j
  let k := accuracy J j
  have e := (turn_small (show 2 ≤ k by unfold k; omega)).2.2.2
  have z : 4/(crease k:ℝ) ≤ step j := by
    rw [crease,Rat.cast_pow,Rat.cast_ofNat,step,div_le_div_iff₀
      (by positivity) (by positivity),one_mul,show (4:ℝ) = 2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold k;omega)
  have x : π-supportAngle J j ≤ step j := e.le.trans z
  have b : 4/(crease k:ℝ) ≤ 1/2 := by
    rw [crease,Rat.cast_pow,Rat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,show (4:ℝ)*2 = 2^3 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by unfold k;omega)
  have c : π-supportAngle J j ≤ 1/2 := e.le.trans b
  exact ⟨(included_spec (crease_large k)).1,by linarith only [two_le_pi,c],x⟩

theorem support_seat (d : Bool) (i : Fin (groups J)) {x : R}
    (a : residual (stand J j (before d i)) x = 0)
    (b : residual (stand J j (some (d,i))) x = 0) :
    ∃ F : Frame, F.origin = SaddleKin.point x ∧ Topology.Section F (supportAngle J j)
      (stand J j (before d i)) (stand J j (some (d,i))) := by
  have t := stand_pair J j d i
  change aperture _ _ = supportAngle J j at t
  have u : 0 < sin (supportAngle J j) := by
    rw [supportAngle,(included_spec (crease_large _)).2.2.1]
    have e : (0:ℝ) < crease (accuracy J j) := by exact_mod_cast zero_lt_one.trans_le (crease_large _)
    positivity
  obtain ⟨F,v,w,y⟩ := normal_frame (unit_real (stand_unit J j (before d i)))
    (unit_real (stand_unit J j (some (d,i)))) (t.symm ▸ u) (SaddleKin.point x)
  erw [t] at y
  refine ⟨F,v,w,y,?_,?_,u⟩
  · rw [v,Frame.flip]
    exact sub_eq_zero.mp a
  rw [v,Frame.flip]
  exact sub_eq_zero.mp b

#print axioms support_seat
end PairedInteger.Strip.Socket
end
