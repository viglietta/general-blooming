import DividerPoseSafeFrame

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
namespace Scheme
open Real

def bent (I : SingleCut.Instance n) := Angles.bends I direction

theorem turn_frame (F : Frame) (σ : ℝ) (P : V) :
    coords (turnAt F.z (-sin σ,1-cos σ) F.origin P) =
      F.basis.symm (SaddleShell.turn 0 0 (π-σ-π) (F.basis (coords P))) := by
  have g : F.z = sm (√(SaddleKin.sq F.z)) F.z := by
    rw [F.sz,sqrt_one]
    ext <;> simp [sm]
  apply F.basis.injective
  rw [Homeomorph.apply_symm_apply]
  change F.localize (turnAt _ _ _ _) = SaddleShell.turn _ _ _ (F.localize P)
  rw [F.entire _ g]
  simp only [circleMap,F.sz,sqrt_one,SaddleShell.turn,show π-σ-π = -σ by ring,
    sin_neg,cos_neg]
  ext <;> ring

theorem norm_axis (d : Side) (r a : ℝ) :
    √(SaddleKin.sq (d.axis (r^10) a)) = Lever.ratio r a := by
  unfold Lever.ratio
  apply congrArg Real.sqrt
  cases d <;> simp only [Side.axis,leftD,rightD,SaddleKin.sq,dot] <;> ring

theorem left_frame (r a t s c : ℝ) (P : V) :
    (Lever.pivotL r a t s c).move P =
    turnAt (lineFrame .left r a t).z (-s,1-c) (lineFrame .left r a t).origin P := by
  let F := lineFrame .left r a t
  have base : (Lever.pivotL r a t s c).o = F.origin := by
    ext <;> simp [Lever.pivotL,F,lineFrame,Side.hinge,leftH,line]
  have z : (Lever.pivotL r a t s c).d = sm (-1) F.z := by
    simp only [Lever.pivotL,F,lineFrame,normalized,norm_axis]
    ext <;> simp only [Side.axis,leftD,sm] <;> ring
  unfold Pivot.move turnAt
  rw [base,z]
  change _ = add F.origin (transform F.z _ _ (sub P F.origin))
  ext <;> simp only [transform,add,cross,sm,Lever.pivotL] <;> ring

theorem right_frame (r a t s c : ℝ) (P : V) :
    (Lever.pivotR r a t s c).move P =
    turnAt (lineFrame .right r a t).z (s,1-c) (lineFrame .right r a t).origin P := by
  let F := lineFrame .right r a t
  have base : (Lever.pivotR r a t s c).o = F.origin := by
    ext <;> simp [Lever.pivotR,F,lineFrame,Side.hinge,rightH,line]
    ring
  have z : (Lever.pivotR r a t s c).d = F.z := by
    simp only [Lever.pivotR,F,lineFrame,normalized,norm_axis]
    rfl
  unfold Pivot.move turnAt
  rw [base,z]
  rfl

theorem turn_left (σ : ℝ) (i : Fin (groups I)) (q : Blade I → ℝ) (P : V) :
    coords (((bent I σ).L Z S (2*i.val)).move P) =
      Z.action S σ q (.inl (some (false,i))) (coords P) := by
  rw [Angles.left,Angles.pL,left_frame]
  simp only [bent,Angles.bends,direction,show 2*i.val%2=0 by omega,ite_true,one_mul]
  exact turn_frame (Z.swing S false i) σ P

theorem turn_right (σ : ℝ) (i : Fin (groups I)) (q : Blade I → ℝ) (P : V) :
    coords (((bent I σ).R Z S (2*i.val+1)).move P) =
      Z.action S σ q (.inl (some (true,i))) (coords P) := by
  rw [Angles.right,Angles.pR,right_frame]
  simp only [bent,Angles.bends,direction,show ¬ (2*i.val+1)%2=0 by omega,
    ite_false,neg_one_mul,sin_neg,cos_neg]
  exact turn_frame (Z.swing S true i) σ P

#print axioms turn_left
#print axioms turn_right
end Scheme
end FreeNet.Distributed.Twelve
