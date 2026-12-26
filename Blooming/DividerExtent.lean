import DividerCosts
import DividerPoseSafePanel
import MountTurn
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open SaddleKin
namespace Strip

theorem either_end {J : Type} (T : Strip r J) (small : ∀ j, T.site j ≤ 1/(1000*r))
    {x : Point} (a : T.admissible x) :
    (∃ v, |v| ≤ 11/10 * GuardChord.reach r ∧ v ≤ 0 ∧
      x = attachment r T.s T.I T.A v) ∨ (|x.1| ≤ 1/r ∧ |x.2| ≤ r^6) := by
  have pr := T.small.pos
  have joint' (t : ℝ) (ht : |t| ≤ 1/2) :
      ∃ v, |v| ≤ 11/10 * GuardChord.reach r ∧ v ≤ 0 ∧
        T.joint t = attachment r T.s T.I T.A v := by
    have b := attachment_range T.small T.lo T.hi ht
    refine ⟨_,?_,?_,rfl⟩
    · rw [abs_le]
      constructor <;> linarith only [b.1,b.2,reach_big T.small]
    linarith only [b.2,reach_big T.small]
  rcases a with rfl|rfl|⟨j,hj,y,hy,hy',rfl⟩
  · exact .inl (joint' _ (by norm_num))
  · exact .inl (joint' _ (by norm_num))
  right
  constructor
  · change |y| ≤ 1/r
    have e : 1/(1000*r) = (1/r)/1000 := by field_simp
    have big : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [T.small.tiny])
    rw [abs_le]
    constructor <;> linarith only [big,e,small j,T.first j,
      abs_le.mp (T.in_range hy hy'),T.small.drop 24 0]
  · have e : |T.s| ≤ 1 := by nlinarith [sq_abs T.s,T.sign,abs_nonneg T.s]
    change |T.s * (T.chordAt j).atX y| ≤ r^6
    linarith only [Pair.abs_prod e (T.sample_height hy hy' hj),
      T.small.drop 18 6,pow_pos pr 18]

theorem span (T : Rail r) (pr : 0 < r) {v} (hv : |v| ≤ 11/10 * GuardChord.reach r) :
    |line T.I T.A v| ≤ 6/r := by
  have e : r^39*GuardChord.reach r = 1/r := by unfold GuardChord.reach; field_simp
  have b := Pair.abs_prod T.slope hv
  rw [show (2:ℝ)*r^39*(11/10*GuardChord.reach r) = (11/5)*(1/r) by rw [← e]; ring] at b
  have h : 0 < 1/r := by positivity
  rw [show (6:ℝ)/r = 6*(1/r) by ring,line,abs_le]
  have u := T.intercept
  rw [show (2:ℝ)/r = 2*(1/r) by ring] at u
  constructor <;> linarith only [abs_le.mp u,abs_le.mp b,h]

end Strip

namespace Board
variable {Z : Scheme I} (B : Board Z r) (l : Row I) (k : Col I)

theorem fitL (H : Front.Sound .left (B.row l)) (E : (B.model l k).Design r)
    (small : ∀ j, (B.col j).i ≤ 1/(1000*r)) :
    B.generators (.inl l) ⊆ (B.model l k).leftBounds r := by
  intro x hx
  have a := (B.bladeL l).original x hx
  have low := B.lower l k a
  rcases (B.leftStrip l).either_end small a with ⟨v,hv,_,rfl⟩|⟨first,second⟩
  · let R := B.row l
    have h : R.I = intercept R.i (2*r^20*R.i) (1/r^3) (r^10) := H.base
    have e : attachment r (B.leftStrip l).s (B.leftStrip l).I (B.leftStrip l).A v =
        ((leftH (1/r^3) (r^10) R.I R.A v).y,(leftH (1/r^3) (r^10) R.I R.A v).z) := by
      rw [show (B.leftStrip l).s = 1 from B.left l]
      exact attachment_left _ _ _ _
    rw [e] at low ⊢
    let P := leftH (1/r^3) (r^10) R.I R.A v
    have hp : leftPlane R.i (2*r^20*R.i) (r^10) R.A P ∧ Q (1/r^3) (r^10) P = 0 := by
      apply (left_axis (H.toSmall.den (tangent_bound H.toSmall R.row))).mpr
      rw [← h]
      rfl
    have eq : (B.model l k).x v P.z = P.x := hp.1.symm
    have dq : (B.model l k).depthL r v P.z = 0 := by unfold Pair.depthL; rw [eq]; exact hp.2
    have pr := H.pos
    refine ⟨?_,low,dq.ge,dq.le.trans (by positivity)⟩
    change |(B.model l k).x v P.z| ≤ _
    rw [eq]
    exact Strip.span R pr hv
  · exact E.core_left first (abs_le.mp second).2 low

theorem fitR (H : Front.Sound .right (B.col k)) (E : (B.model l k).Design r)
    (small : ∀ j, (B.row j).i ≤ 1/(1000*r)) :
    B.generators (.inr k) ⊆ (B.model l k).rightBounds r := by
  intro x hx
  have a := (B.bladeR k).original x hx
  have low := B.upper l k a
  rcases (B.rightStrip k).either_end small a with ⟨v,hv,neg,rfl⟩|⟨first,second⟩
  · let R := B.col k
    have h : R.I = intercept R.i (2*r^20*R.i) (-(1/r^3)) (r^10) := H.base
    have e : attachment r (B.rightStrip k).s (B.rightStrip k).I (B.rightStrip k).A v =
        ((rightH (1/r^3) (r^10) R.I R.A v).x,(rightH (1/r^3) (r^10) R.I R.A v).z) := by
      rw [show (B.rightStrip k).s = -1 from B.right k]
      exact attachment_right _ _ _ _
    rw [e] at low ⊢
    let P := rightH (1/r^3) (r^10) R.I R.A v
    have hp : rightPlane R.i (2*r^20*R.i) (r^10) R.A P ∧ Q (1/r^3) (r^10) P = 0 := by
      apply (right_axis (H.toSmall.den (tangent_bound H.toSmall R.row))).mpr
      rw [← h]
      rfl
    have eq : (B.model l k).v v P.z = P.y := hp.1.symm
    have dq : (B.model l k).depthR r v P.z = 0 := by unfold Pair.depthR; rw [eq]; exact hp.2
    have pr := H.pos
    refine ⟨?_,neg.trans (by positivity),low,dq.ge,dq.le.trans (by positivity)⟩
    change |(B.model l k).v v P.z| ≤ _
    rw [eq]
    exact Strip.span R pr hv
  · exact E.core_right first (abs_le.mp second).1 low

end Board
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)
theorem bounds : (Z.board S).Bounds := by
  intro l k y z u w left right
  let B := Z.board S
  have h := Front.soundL Z S l
  have g := Front.soundR Z S k
  have e : (B.model l k).Design r :=
    (Pair.mounted B.small (B.row l).row (B.col k).row
     h.direction (abs_le.mp (B.row l).slope).2 g.direction (abs_le.mp (B.col k).slope).2
     _ _ _).1
  have x := B.fitL l k h e (fun _ => (Nat.cast_le.mpr (place_le _ _)).trans S.right.room)
  have t := B.fitR l k g e (fun _ => (Nat.cast_le.mpr (place_le _ _)).trans S.left.room)
  obtain ⟨m,a,b,c,d⟩ := e.hull_extent x t left right
  have d0 := S.large
  have pr := S.left.pos
  exact ⟨m,a,b,c,d,fun hg => B.guarded l k hg (le_mul_of_one_le_right (pow_pos pr 45).le
    (one_le_pow₀ (show 1 ≤ 1000*D by linarith))) left right m⟩

#print axioms bounds
end FreeNet.Distributed.Twelve
