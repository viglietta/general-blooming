import DividerSpineLift
import DividerPoseSafeFlat
import DividerPoseSafeStage

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount SaddlePolygon
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

namespace Front
variable {r q : ℝ} {d : Side} {R : Rail r} {x : Point}

def Allows (d : Side) (R : Rail r) (q : ℝ) :=
  lowerFlat (axis d R) (rate d R) < q ∧ q ≤ flat d R

theorem Sound.on_joint (H : Sound d R) (hx : x ∈ Panel R)
    (allowed : Allows d R q) (hz : depth r (move d R q x) = 0)
    (line_le : d.X (move d R q x) ≤ SaddleKin.line R.I R.A (d.Y (move d R q x))) :
    x ∈ Rim R := by
  obtain ⟨u,hu,v,hv,a,b,ha,hb,e,rfl⟩ := hx
  rcases hb.eq_or_lt with z|p
  · subst b
    rw [show a = 1 by linarith,one_smul,zero_smul,add_zero]
    exact hu
  obtain ⟨t,_,rfl⟩ := hu
  have m : depth r (lift d R (a • GuardChord.attachment r R.s R.I R.A t + b • v)) =
      b * depth r (lift d R v) := by
    rw [blend d R _ _ a b e,H.joint,show a = 1-b by linarith only [e]]
    exact interpolate_Q _ _ _ (hinge_q d R t)
  have K := Bridge.scale H.toSmall
  have pos : 0 < depth r (lift d R v) := by
    linarith only [(abs_le.mp (H.core_depth hv)).1,K.small,K.deep,K.big]
  have bpos := mul_pos p pos
  exfalso
  rcases allowed.2.eq_or_lt with h|h
  · subst q
    rw [← sub_nonpos,(H.kinematics _ _).1,m] at line_le
    exact (mul_pos bpos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) H.flat_bound)).not_ge line_le
  rw [(H.kinematics _ _).2,m] at hz
  exact (mul_pos bpos (stays_above (one_pos.trans_le H.norm.1) allowed.1 h)).ne' hz

end Front

namespace Scheme
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) {p : DividerTree.Support (groups I)}
    {z x : Point} {q : ℝ}

theorem row_contact (l : Row I) (hz : z ∈ Z.support S p) (hx : x ∈ Front.blade Z S (.inl l))
    (allowed : Front.Allows .left ((Z.board S).row l) q)
    (e : Front.move .left ((Z.board S).row l) q x = S.leftChain.onto r z) :
    p = Z.D.mount (.inl l) ∧
    ∃ a, |a| ≤ 1/2 ∧ x = ((Z.board S).leftStrip l).joint a ∧ z = Z.rowPoint S l a := by
  let R := (Z.board S).row l
  have dep : Front.depth r (Front.move .left R q x) = 0 := by
    rw [show Front.move .left R q x = _ from e]; exact S.leftChain.onto_plane r z
  have gap : (Front.move .left R q x).x ≤ SaddleKin.line R.I R.A (Front.move .left R q x).y := by
    rw [show Front.move .left R q x = _ from e]
    exact (hz.1.1.1.1 _ (Nat.sub_le_sub_right (place_le Z.rowKey l) 1)).trans_eq
      (S.leftChain.rail_param _ _)
  obtain ⟨t,ht,he⟩ := (Front.soundL Z S l).on_joint (Front.panelL Z S l hx) allowed dep gap
  let a := t-Front.center R
  have eq : x = ((Z.board S).leftStrip l).joint a := by
    change x = GuardChord.attachment _ _ _ _ (Front.center R + a)
    rw [show Front.center R + a = t by unfold a; ring]
    exact he
  have pt := S.leftChain.onto_injective r
    (e.symm.trans ((congrArg (Front.move .left R q) eq).trans (Z.row_lift S l q a)))
  subst z
  exact ⟨(Z.row_owner S l (S.leftChain.left_anchor _ ((S.leftChain.joint_range _).mpr ht))).mp hz,
    a,ht,eq,rfl⟩

theorem col_contact (k : Col I) (hz : z ∈ Z.support S p) (hx : x ∈ Front.blade Z S (.inr k))
    (allowed : Front.Allows .right ((Z.board S).col k) q)
    (e : Front.move .right ((Z.board S).col k) q x = S.leftChain.onto r z) :
    p = Z.D.mount (.inr k) ∧
    ∃ a, |a| ≤ 1/2 ∧ x = ((Z.board S).rightStrip k).joint a ∧ z = Z.colPoint S k a := by
  let R := (Z.board S).col k
  have dep : Front.depth r (Front.move .right R q x) = 0 := by
    rw [show Front.move .right R q x = _ from e]; exact S.leftChain.onto_plane r z
  have gap : (Front.move .right R q x).y ≤ SaddleKin.line R.I R.A (Front.move .right R q x).x := by
    rw [show Front.move .right R q x = _ from e]
    exact (hz.1.2.1.1.1 _ (Nat.sub_le_sub_right (place_le Z.colKey k) 1)).trans_eq
      (S.rightChain.rail_param _ _)
  obtain ⟨t,ht,he⟩ := (Front.soundR Z S k).on_joint (Front.panelR Z S k hx) allowed dep gap
  let a := t-Front.center R
  have eq : x = ((Z.board S).rightStrip k).joint a := by
    change x = GuardChord.attachment _ _ _ _ (Front.center R + a)
    rw [show Front.center R + a = t by unfold a; ring]
    exact he
  have pt := S.leftChain.onto_injective r
    (e.symm.trans ((congrArg (Front.move .right R q) eq).trans (Z.col_lift S k q a)))
  subst z
  exact ⟨(Z.col_owner S k (S.rightChain.right_anchor _ ((S.rightChain.joint_range _).mpr ht))).mp hz,
    a,ht,eq,rfl⟩

#print axioms row_contact
#print axioms col_contact
end Scheme
end FreeNet.Distributed.Twelve
