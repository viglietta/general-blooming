import DividerPoseSafeChart
import DividerPoseSafeFlat

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

theorem opening_bounds (H : Sound d R) (hx : x ∈ Panel R)
    (hq : 0 ≤ q) (hf : q ≤ flat d R) :
    let a := depth r (lift d R x) / D (tilt R) (r^10) * U (axis d R) q
    let b := depth r (lift d R x) / D (tilt R) (r^10) * B (axis d R) q
    |a| ≤ 2/r^3 ∧ -(20*r^24) ≤ a ∧ 0 ≤ b ∧ b ≤ 2/r^3 := by
  have K := Bridge.scale H.toSmall
  have ⟨hd,hd'⟩ := H.shallow hx
  have g := H.plate
  have hm : 0 < 1/r^3 := by linarith only [K.big,K.deep]
  have hq₀ := div_nonneg hd g.dpos.le
  have hq₁ : depth r (lift d R x) / D (tilt R) (r^10) ≤ 8*(1/r^3)/5 := by
    rw [div_le_iff₀ g.dpos]
    linarith only [hd',hm,mul_le_mul_of_nonneg_left g.denom.1 hm.le]
  have hu : 0 ≤ U (axis d R) q := div_nonneg (by positivity) (chart_pos _ _).le
  have hb : 0 ≤ B (axis d R) q := div_nonneg (by positivity) (chart_pos _ _).le
  have ha := H.norm.1
  have h₁ := (abs_le.mp (motion_bounds ha q).1).2
  have h₂ := (abs_le.mp H.rate_bound).2
  have h₃ : 0 ≤ ratio (axis d R) (rate d R) q := by
    have pos := one_pos.trans_le ha
    rcases hf.eq_or_lt with eq | lt
    · subst q; exact (ends_flat pos _).ge
    exact (stays_above pos (((flat_signs pos _).1).trans_le hq) lt).le
  unfold ratio C at h₃
  have h₄ : B (axis d R) q ≤ 5/4 := by
    linarith only [mul_le_mul h₂ h₁ hu (show 0 ≤ 2*r^10 by linarith [K.kpos]),
      mul_le_mul_of_nonneg_right ha hb,K.tiny,h₃]
  intro a b
  have pa : 0 ≤ a := mul_nonneg hq₀ hu
  rw [abs_of_nonneg pa,show (2:ℝ)/r^3=2*(1/r^3) by ring]
  refine ⟨?_,by linarith only [pa,pow_pos H.pos 24],mul_nonneg hq₀ hb,?_⟩
  · unfold a
    linarith only [hq₁,hm,mul_le_mul_of_nonneg_left h₁ hq₀]
  · unfold b
    linarith only [hq₁,mul_le_mul_of_nonneg_left h₄ hq₀]

variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
variable {l : Row I} {k : Col I} {y z u w : ℝ}

theorem opening_formula (l : Row I) (k : Col I) (y z q : ℝ) :
    let G := Z.board S
    let P := G.model l k
    let R := G.row l
    let h := depth r (lift .left R (y,z)) / D (tilt R) (r^10)
    move .left R q (y,z) = (P.leftMove y z (h * U (axis .left R) q)
      (h * B (axis .left R) q)).spatial := by
  intro G P R h
  have E := soundL Z S l
  have hP : leftPlane R.i (tilt R) (r^10) R.A (lift .left R (y,z)) := rfl
  unfold move rotate hinge
  rw [E.base]
  refine (left_turn E.plate.dpos.ne' hP (1/r^3) 0 q).trans ?_
  ext <;> simp only [displaced,add,sm,leftN,Pair.leftMove,Vector.spatial,P,G,
    Board.model,Pair.mount,R,Pair.slope,alpha,D,Pair.axisL,Pair.normalL,Vector.cross,cross,
    leftD,h,axis,Side.axis,depth,tilt,lift,DividerPose.leftRef,DividerPose.slope,Pair.x] <;> ring

theorem left_release
    (hl : (y,z) ∈ blade Z S (.inl l)) (hr : (u,w) ∈ blade Z S (.inr k))
    (hq : five r ≤ q) (fin : q ≤ flat .left ((Z.board S).row l)) :
    Far r (move .left ((Z.board S).row l) q (y,z))
      (move .right ((Z.board S).col k) (five r) (u,w)) := by
  have pr := S.left.pos
  obtain ⟨E,_,_,qr,qr',g⟩ := bounds Z S l k hl hr
  obtain ⟨h,_,hn⟩ := model Z S l k
  obtain ⟨ha,amin,hb,bmax⟩ := opening_bounds (soundL Z S l) (panelL Z S l hl)
    ((show 0 ≤ five r by unfold five; positivity).trans hq) fin
  rw [opening_formula Z S l k, five, chart_right Z S l k 0]
  intro bad
  by_cases test : Z.P.guard l k
  · exact (h.guard_release_clear (g test) qr qr' hn (t:=5) (by norm_num) ha amin hb bmax)
      ⟨bad.1,bad.2.1,bad.2.2⟩
  exact (h.release_clear E qr qr' hn (rect_bands (padded I) (selector I) (marked I) l k).2.2
    ha amin hb bmax) ⟨bad.1,bad.2.1,bad.2.2⟩

theorem right_release
    (hl : (y,z) ∈ blade Z S (.inl l)) (hr : (u,w) ∈ blade Z S (.inr k))
    (hq : five r ≤ q) (fin : q ≤ flat .right ((Z.board S).col k)) :
    move .left ((Z.board S).row l) (flat .left ((Z.board S).row l)) (y,z) ≠
      move .right ((Z.board S).col k) q (u,w) := by
  have h := soundL Z S l
  have f := soundR Z S k
  have pr := S.left.pos
  have low := (flat_signs (one_pos.trans_le f.norm.1) (rate .right ((Z.board S).col k))).1
  have lo := low.trans_le ((show 0 ≤ five r by unfold five; positivity).trans hq)
  have e := h.coplanar (y,z)
  have a := h.flat_out (panelL Z S l hl)
  intro bad
  rw [bad] at e a
  exact (lt_asymm a (f.root_out (panelR Z S k hr) lo fin e))

theorem opposite {q : Blade I → ℝ} (stage : Stage Z S q) {a b : SaddlePolygon.Point}
    (hl : a ∈ blade Z S (.inl l)) (hr : b ∈ blade Z S (.inr k)) :
    put Z S q (.inl l) a ≠ put Z S q (.inr k) b := by
  obtain ⟨y,z⟩ := a
  obtain ⟨u,w⟩ := b
  rcases stage with ⟨p,h,rfl⟩|rel
  · exact (chart_clear Z S h hl hr).ne S.left.pos
  simp only [put,Sum.elim_inl,Sum.elim_inr]
  rcases rel.cross with h|h
  · rw [h k]
    exact (left_release Z S hl hr (rel.span (.inl l)).1 (rel.span (.inl l)).2).ne S.left.pos
  rw [h l]
  exact right_release Z S hl hr (rel.span (.inr k)).1 (rel.span (.inr k)).2

#print axioms left_release
#print axioms opposite

end FreeNet.Distributed.Twelve.Front
