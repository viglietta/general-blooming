import StripGraphSides
import StripPositiveClear

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {r : ℝ} {C : Set Point} {L G : Line}

variable {n : ℕ} {I : SingleCut.Instance n} {D M : ℝ}
  (Z : Scheme I) (S : Scale I r D)
open SaddleMount.Strip.Positive (CoordsFit)

theorem same (b : Blade I) (x : XY) :
    Redirect.folded Z S (rest I) b x = Z.spatial S (Front.dial r (Twelve.home I)) (.inr b) x := by
  rw [Redirect.folded,ref_leaf,← Z.at_rest S _ _ _,Z.shifted_blade,Front.spin_dial]

theorem span (h : gentle L) (x y : XY) (b : ‖x-y‖ ≤ M) :
    gap (L.map x) (L.map y) ≤ 3*M := by
  have hp := (norm_nonneg _).trans b
  have d := (slope_bound h x y).trans (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
  have e {a b : ℝ} (h : |a| ≤ b) : a^2 ≤ b^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  apply (sq_le_sq₀ (nn _ _) (by positivity)).mp
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub] at b
  rw [square]
  simp only [sqDist,Line.map]
  linarith only [e d,e b.1,e b.2,sq_nonneg M]

theorem spread (b : Blade I) (x y : XY) (h : ‖x-y‖ ≤ M) :
    gap (Redirect.folded Z S (rest I) b x) (Redirect.folded Z S (rest I) b y) ≤ 3*M := by
  rcases b with l|k
  · rw [← matchL,← matchL,preserve (leafAt Z S (rest I) (.inl l)).isom]
    exact span (shallow S.left.toSmall _) _ _ h
  · rw [← matchR,← matchR,preserve (flip.thenDo (leafAt Z S (rest I) (.inr k))).isom]
    exact span (shallow S.left.toSmall _) _ _ h

theorem sample (b : Blade I) : ∃ x ∈ Front.blade Z S b, ‖x‖ ≤ 2*GuardChord.reach r := by
  rcases b with l|k
  · exact ⟨_,subset_convexHull ℝ _ ((Z.board S).bladeL l).front,
      ((Z.board S).leftStrip l).hinge_norm (by norm_num)⟩
  · exact ⟨_,subset_convexHull ℝ _ ((Z.board S).bladeR k).front,
      ((Z.board S).rightStrip k).hinge_norm (by norm_num)⟩

theorem radius (h : CoordsFit Z S M) (b : Blade I) (x : XY) (hx : ‖x‖ ≤ GuardChord.reach r) :
    rad (Redirect.folded Z S (rest I) b x) ≤ M+9*GuardChord.reach r := by
  obtain ⟨y,hy,w⟩ := sample Z S b
  have p : rad (Redirect.folded Z S (rest I) b y) ≤ M := by
    rw [same]
    exact h _ _ _ hy
  have m : ‖x-y‖ ≤ 3*GuardChord.reach r := by linarith only [hx,w,norm_sub_le x y]
  apply (bound _ (Redirect.folded Z S (rest I) b y)).trans
  linarith only [p,spread Z S b x y m]

end FreeNet.Distributed.Twelve.Hinge.Graph
end
