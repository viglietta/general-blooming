import DividerSpineHinge
import DividerPoseSafe

noncomputable section
namespace FreeNet.Distributed
open SaddleMount SaddleMount.GuardChord SaddlePolygon SaddleKin
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

namespace DividerSpine.Chain
variable (C : Chain)

def onto (r : ℝ) (z : Point) : V :=
  let x := -C.T*z.2
  let y := -C.T*z.1
  ⟨x,y,1/r^3+r^10*(x-y)⟩

theorem onto_injective (r : ℝ) : Function.Injective (C.onto r) := by
  intro p q e
  have t : -C.T ≠ 0 := neg_ne_zero.mpr C.T_pos.ne'
  exact Prod.ext (mul_left_cancel₀ t (congrArg V.y e)) (mul_left_cancel₀ t (congrArg V.x e))

theorem onto_plane (r : ℝ) (z : Point) :
    Q (1/r^3) (r^10) (C.onto r z) = 0 := sub_self _

def atJoint (i : ℕ) (a : ℝ) := center i - C.w*a

@[simp] theorem joint_lo (i : ℕ) : C.atJoint i (1/2) = C.lo i := by
  unfold atJoint lo; ring

@[simp] theorem joint_hi (i : ℕ) : C.atJoint i (-(1/2)) = C.hi i := by
  unfold atJoint hi; ring

theorem joint_range (i : ℕ) {a : ℝ} :
    C.atJoint i a ∈ Set.Icc (C.lo i) (C.hi i) ↔ |a| ≤ 1/2 := by
  rw [Set.mem_Icc,abs_le]
  unfold atJoint lo hi
  constructor
  · intro h
    constructor <;> apply le_of_mul_le_mul_left _ C.width <;> linarith only [h]
  · intro h
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 C.width.le,
      mul_le_mul_of_nonneg_left h.2 C.width.le]

theorem joint_param (i : ℕ) (a : ℝ) :
    -C.T*C.atJoint i a = -C.T*center i+a := by
  unfold atJoint
  linarith only [congrArg (· * a) C.T_mul]

theorem rail_param (i : ℕ) (u : ℝ) :
    C.rail i u = SaddleKin.line (C.I i) (slope C.I i / C.T) (-C.T*u) := by
  have ht := C.T_pos.ne'
  unfold rail SaddleKin.line
  field_simp
  ring

theorem onto_left (r : ℝ) (i : ℕ) (a : ℝ) :
    C.onto r (C.anchor false i (C.atJoint i a)) =
    leftH (1/r^3) (r^10) (C.I i) (slope C.I i/C.T) (-C.T*center i+a) := by
  change V.mk (-C.T*C.crossAt _) (-C.T*C.atJoint i a)
    (1/r^3 + r^10*(-C.T*C.crossAt _ - -C.T*C.atJoint i a)) = _
  rw [C.crossAt_mul,C.rail_param,C.joint_param]
  rfl

theorem onto_right (r : ℝ) (i : ℕ) (a : ℝ) :
    C.onto r (C.anchor true i (C.atJoint i a)) =
    rightH (1/r^3) (r^10) (C.I i) (slope C.I i/C.T) (-C.T*center i+a) := by
  change V.mk (-C.T*C.atJoint i a) (-C.T*C.crossAt _)
    (1/r^3 + r^10*(-C.T*C.atJoint i a - -C.T*C.crossAt _)) = _
  rw [C.crossAt_mul,C.rail_param,C.joint_param]
  rfl

end DividerSpine.Chain

namespace Twelve.Front
variable {r : ℝ} {R : Rail r}

theorem attachL (H : Sound .left R) (q t : ℝ) :
    move .left R q (attachment r 1 R.I R.A t) = hinge .left R t := by
  let p := leftH (1/r^3) (r^10) R.I R.A t
  have he : p = leftH (1/r^3) (r^10) (intercept R.i (tilt R) (1/r^3) (r^10)) R.A p.y := by
    change leftH _ _ R.I R.A t = leftH _ _ _ R.A t
    rw [H.base]
    rfl
  have e := ((left_axis H.plate.dpos.ne').mpr he).1
  have hv : lift .left R (p.y,p.z) = p := V.ext e.symm rfl rfl
  unfold move
  rw [attachment_left]
  change rotate .left R q (lift .left R (p.y,p.z)) = _
  rw [hv]
  exact pinned .left R q t

theorem attachR (H : Sound .right R) (q t : ℝ) :
    move .right R q (attachment r (-1) R.I R.A t) = hinge .right R t := by
  let p := rightH (1/r^3) (r^10) R.I R.A t
  have he : p = rightH (1/r^3) (r^10) (intercept R.i (tilt R) (-(1/r^3)) (r^10)) R.A p.x := by
    change rightH _ _ R.I R.A t = rightH _ _ _ R.A t
    rw [H.base]
    rfl
  have e := ((right_axis H.plate.dpos.ne').mpr he).1
  have hv : lift .right R (p.x,p.z) = p := V.ext rfl e.symm rfl
  unfold move
  rw [attachment_right]
  change rotate .right R q (lift .right R (p.x,p.z)) = _
  rw [hv]
  exact pinned .right R q t

end Twelve.Front

namespace Twelve.Scheme
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D)

def rowPoint (l : Row I) (a : ℝ) :=
  let i := Z.rowNum l-1
  S.leftChain.anchor false i (S.leftChain.atJoint i a)

def colPoint (k : Col I) (a : ℝ) :=
  let i := Z.colNum k-1
  S.rightChain.anchor true i (S.rightChain.atJoint i a)

theorem row_lift (l : Row I) (q a : ℝ) :
    Front.move .left ((Z.board S).row l) q (((Z.board S).leftStrip l).joint a) =
    S.leftChain.onto r (Z.rowPoint S l a) := by
  let R := (Z.board S).row l
  exact (Front.attachL (Front.soundL Z S l) q (-GuardChord.reach r*R.u+a)).trans
    (S.leftChain.onto_left r (Z.rowNum l-1) a).symm

theorem col_lift (k : Col I) (q a : ℝ) :
    Front.move .right ((Z.board S).col k) q (((Z.board S).rightStrip k).joint a) =
    S.leftChain.onto r (Z.colPoint S k a) := by
  let R := (Z.board S).col k
  exact (Front.attachR (Front.soundR Z S k) q (-GuardChord.reach r*R.u+a)).trans
    (S.rightChain.onto_right r (Z.colNum k-1) a).symm

#print axioms row_lift
#print axioms col_lift
end Twelve.Scheme
end FreeNet.Distributed
