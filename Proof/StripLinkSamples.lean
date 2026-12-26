import StripLinkEstimate

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {u : U} {a : Angles I}

open Travel SaddleMount.GuardChord
open SaddleMount.DividerSolve (Vec)

theorem samples {P : Pose I} {B : Board Z r} {l : Row I} {k : Col I} {T : ℕ → ℝ}
    (h : (P.scene B l k).Ready D T) (X : Vec) (H : Inside X) :
    ‖P.testL B l k X‖ ≤ GuardChord.reach r ∧ ‖P.testR B l k X‖ ≤ GuardChord.reach r := by
  let i := (B.row l).i
  let j := (B.col k).i
  have p : Site r i (B.row l).A (P.s l) := h.left
  have q : Site r j (B.col k).A (P.t k) := h.right
  have hy : |y r j (P.t k) X| ≤ 1/(500*r) := (q.trial_h (H 0)).2
  have hu : |u r i (P.s l) X| ≤ 1/(500*r) := (p.trial_h (H 1)).2
  have hz : |z r i j (P.t k) X| ≤ 10*r^18 :=
    trial_v p.toSmall (p.height q) q.tilt q.signal (H 2)
  have hw : |w r i j (P.s l) X| ≤ 10*r^18 := by
    unfold w
    rw [sub_eq_add_neg,← neg_mul]
    exact trial_v p.toSmall (p.height q) (by rw [abs_neg]; exact p.tilt) p.signal (H 3)
  have hr := p.pos
  have a : 1/(500*r) ≤ GuardChord.reach r := by
    rw [show 1/(500*r) = (1/r)/500 by field_simp]
    linarith only [site_small p.toSmall,reach_big p.toSmall]
  have b : 10*r^18 ≤ GuardChord.reach r := by linarith only [p.drop 18 0,reach_big p.toSmall]
  simp only [Pose.testL,Pose.testR,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨⟨hy.trans a,hz.trans b⟩,⟨hu.trans a,hw.trans b⟩⟩

def AffineBlade (f : SaddlePolygon.Point → Point) :=
  ∀ x y z : SaddlePolygon.Point, ∀ a : ℝ, f (x+a • (y-z)) = f x + a • (f y-f z)

theorem AffineBlade.after {f : SaddlePolygon.Point → Point} (g : AffineBlade f)
    {t : Point → Point} (h : Rigid t) : AffineBlade (fun x => t (f x)) := by
  intro x y z a
  dsimp only
  rw [g,h.affine]

theorem to_error {p q : Point} (h : gap p q ≤ r^51) :
    Scene.error r (Frame.xyz p) (Frame.xyz q) := by
  have d := SaddleMount.Strip.Positive.coord_error (Frame.xyz p) (Frame.xyz q)
  exact ⟨d.1.trans h,d.2.1.trans h,d.2.2.trans h⟩


theorem to_error' {p : Point} {v : V} (h : gap p (Pose.xyz v) ≤ r^51) :
    Scene.error r (Frame.xyz p) v := to_error h

theorem near_left {P : Pose I} {B : Board Z r} (l : Row I) (k : Col I) (X : Vec) (q : Point)
    (e : gap q (P.put B (.inl l) (P.testL B l k X)) ≤ r^51) :
    Scene.error r (Frame.xyz q) ((P.scene B l k).left X) := by
  apply to_error'
  simp only [Pose.put,Sum.elim_inl,Pose.testL] at e
  simp only [Scene.left,Scene.rawL,Pose.scene,frontL]
  exact e

theorem near_right {P : Pose I} {B : Board Z r} (l : Row I) (k : Col I) (X : Vec) (q : Point)
    (e : gap q (P.put B (.inr k) (P.testR B l k X)) ≤ r^51) :
    Scene.error r (Frame.xyz q) ((P.scene B l k).right X) := by
  apply to_error'
  simp only [Pose.put,Sum.elim_inr,Pose.testR] at e
  simp only [Scene.right,Scene.rawR,Pose.scene,frontR]
  exact e

end FreeNet.Distributed.Twelve.Hinge
end
