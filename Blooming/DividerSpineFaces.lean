import DividerSpineCarry
import DividerPoseSafeFrame

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleKin SaddlePolygon.Ortho DividerLine
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D)

abbrev planar := Z.panelAt S (Front.finish Z S)

theorem line_height (d : Side) (a t : ℝ) (P : Pt) :
    ((lineFrame d r a t).basis P).2.1 = (S.dock.basis P).2.1 := by
  have h : Q (1/r^3) (r^10) S.dock.origin = 0 := by
    simp [Scale.dock,dockFrame,acrossOrigin,Q]
  have g : Q (1/r^3) (r^10) (lineFrame d r a t).origin = 0 := by
    cases d <;> simp [lineFrame,Side.hinge,leftH,rightH,Q]
  rw [frame_height _ rfl g,frame_height _ rfl h]

theorem section_height (j : Tile I) (P : Pt) :
    ((Z.frame S j).basis P).2.1 = (S.dock.basis P).2.1 := by
  rcases j with (_|⟨_|_,i⟩)|l|k
  · rfl
  · exact line_height S .left _ _ _
  · exact line_height S .right _ _ _
  · exact line_height S .left _ _ _
  · exact line_height S .right _ _ _

theorem planar_height (i : Tile I) (P : Pt) :
    (S.dock.basis ((Z.planar S i).frame.f P)).2.1 = P.2.2 := by
  rcases i with p|l|k
  · change (S.dock.basis (S.dock.basis.symm (P.1,P.2.2,P.2.1))).2.1 = _
    rw [S.dock.basis.apply_symm_apply]
  · let H := Front.soundL Z S l
    change (S.dock.basis ((H.place (Front.flat _ _)).f P)).2.1 = _
    rw [← Z.section_height S (.inr (.inl l))]
    change (H.sectionFrame.basis (H.sectionFrame.basis.symm (SaddleShell.turn 0 0
      (Front.inclination _ _ (Front.flat _ _)-Real.pi) (swap P)))).2.1 = _
    rw [H.sectionFrame.basis.apply_symm_apply,H.flat_angle,sub_self,SaddleShell.turn_zero]
    rfl
  · let H := Front.soundR Z S k
    change (S.dock.basis ((H.place (Front.flat _ _)).f P)).2.1 = _
    rw [← Z.section_height S (.inr (.inr k))]
    change (H.sectionFrame.basis (H.sectionFrame.basis.symm (SaddleShell.turn 0 0
      (Front.inclination _ _ (Front.flat _ _)-Real.pi) (swap P)))).2.1 = _
    rw [H.sectionFrame.basis.apply_symm_apply,H.flat_angle,sub_self,SaddleShell.turn_zero]
    rfl

theorem cut_line (C : DividerSpine.Chain) (m : ℕ) (u : ℝ) :
    C.cut (m-2) u = line (aimAt C m) (slopeAt C m) (-C.T*u) := by
  have h := through C m (-C.T*u)
  rw [show -(-C.T*u)*C.w = u by linarith only [congrArg (· * u) C.T_mul]] at h
  exact h

theorem line_sign (d : Side) (r a t : ℝ) (p : V) (h : Q (1/r^3) (r^10) p = 0) :
    (d.X p ≤ line t a (d.Y p) → 0 ≤ ((lineFrame d r a t).basis (coords p)).1) ∧
    (line t a (d.Y p) ≤ d.X p → ((lineFrame d r a t).basis (coords p)).1 ≤ 0) := by
  change (_ → 0 ≤ dot (cross (normalized (qDir (r^10))) (normalized (d.axis (r^10) a)))
    (sub p (d.hinge (1/r^3) (r^10) t a 0))) ∧ (_ → dot (cross (normalized (qDir (r^10))) (normalized (d.axis (r^10) a)))
      (sub p (d.hinge (1/r^3) (r^10) t a 0)) ≤ 0)
  rw [scaled_cross,cross_gap d _ _ _ _ _ p h]
  constructor
  · intro e
    have := sub_nonneg.mpr e
    positivity
  · intro e
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact sub_nonpos.mpr e

variable {i j : Tile I} {X : Pt}

theorem parent_sign (h : Z.link i j) (hx : X ∈ (Z.planar S i).front) :
    0 ≤ ((Z.frame S j).basis X).1 := by
  rcases i with p|p
  · obtain ⟨z,hz,rfl⟩ := (Z.base_front S p X).mp hx
    have u := S.leftChain.onto_plane r z
    rcases j with t|l|k
    · obtain ⟨s,m,rfl,rfl⟩ := h
      cases s
      · have g := hz.2.1
        rw [DividerSpine.index_before] at g
        have e := sub_nonpos.mp (g.2 m le_rfl)
        exact (line_sign .left r _ _ _ u).1 (e.trans_eq (cut_line S.leftChain (Angles.row Z m) z.1))
      · have g := hz.2.2
        rw [DividerSpine.index_before] at g
        have e := sub_nonpos.mp (g.2 m le_rfl)
        exact (line_sign .right r _ _ _ u).1 (e.trans_eq (cut_line S.rightChain (Angles.col Z m) z.2))
    · exact (Front.soundL Z S l).nonnegative u
        ((hz.1.1.1.1 _ (Nat.sub_le_sub_right (place_le Z.rowKey l) 1)).trans_eq
        (S.leftChain.rail_param _ _))
    · exact (Front.soundR Z S k).nonnegative u
        ((hz.1.2.1.1.1 _ (Nat.sub_le_sub_right (place_le Z.colKey k) 1)).trans_eq
        (S.rightChain.rail_param _ _))
  · exact False.elim h

theorem child_sign (h : Z.link i j) (hx : X ∈ (Z.planar S j).front) :
    ((Z.frame S j).basis X).1 ≤ 0 := by
  rcases i with p|p
  · rcases j with t|l|k
    · obtain ⟨s,m,rfl,rfl⟩ := h
      obtain ⟨z,hz,rfl⟩ := (Z.base_front S _ _).mp hx
      have u := S.leftChain.onto_plane r z
      cases s
      · have e := sub_nonneg.mp (hz.2.1.1 m (Nat.lt_succ_self _))
        exact (line_sign .left r _ _ _ u).2 ((cut_line S.leftChain (Angles.row Z m) z.1).symm.trans_le e)
      · have e := sub_nonneg.mp (hz.2.2.1 m (Nat.lt_succ_self _))
        exact (line_sign .right r _ _ _ u).2 ((cut_line S.rightChain (Angles.col Z m) z.2).symm.trans_le e)
    · obtain ⟨x,hy,rfl⟩ := (Z.front_iff S _ _ X).mp hx
      exact (Front.soundL Z S l).negative (Front.panelL Z S l hy)
    · obtain ⟨x,hy,rfl⟩ := (Z.front_iff S _ _ X).mp hx
      exact (Front.soundR Z S k).negative (Front.panelR Z S k hy)
  · exact False.elim h

theorem flat_supports (h : Z.link i j)
    {a : (Z.planar S i).Edge} {b : (Z.planar S j).Edge}
    (he : (Z.planar S i).foot a = (Z.planar S j).foot b) :
    (Z.planar S i).Support a (Z.frame S j).basis ∧
    (Z.planar S j).Support b (Build.Motion.oppose ∘ (Z.frame S j).basis) := by
  have ht (k : Tile I) (P : Pt) : ((Z.frame S j).basis ((Z.planar S k).frame.f P)).2.1 = P.2.2 :=
    (Z.section_height S j _).trans (Z.planar_height S k P)
  have hz (Y : Pt) (hy : Y ∈ (Z.planar S i).foot a) : ((Z.frame S j).basis Y).1 = 0 :=
    le_antisymm (Z.child_sign S h (Matched.contains _ b (he ▸ hy)))
      (Z.parent_sign S h (Matched.contains _ a hy))
  exact ⟨⟨ht i,hz,fun Y hy => Z.parent_sign S h hy⟩,
    ⟨ht j,fun Y hy => neg_eq_zero.mpr (hz Y (he.symm ▸ hy)),
      fun Y hy => neg_nonneg.mpr (Z.child_sign S h hy)⟩⟩

#print axioms flat_supports
end FreeNet.Distributed.Twelve.Scheme
