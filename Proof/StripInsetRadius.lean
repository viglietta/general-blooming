import StripInsetTransfer

noncomputable section
namespace FreeNet.Distributed.Twelve.Inset
open SaddlePolygon
open scoped Classical
set_option maxHeartbeats 420000

theorem determinant {u v u' v' : Point} {M δ : ℝ} (m : 0 ≤ M)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hu' : ‖u'-u‖ ≤ δ) (hv' : ‖v'-v‖ ≤ δ) (d : δ ≤ M) :
    |wedge u v| ≤ |wedge u' v'| + 6*δ*M := by
  have nn := (norm_nonneg _).trans hu'
  have bv : ‖v'‖ ≤ 2*M := by linarith [norm_sub_norm_le v' v]
  have a := (wedge_le (u'-u) v').trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 2)) bv (norm_nonneg _) (by positivity))
  have b := (wedge_le u (v'-v)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hv' (norm_nonneg _) (by positivity))
  have e : wedge u v = wedge u' v' - (wedge (u'-u) v' + wedge u (v'-v)) := by
    simp [wedge]
    ring
  rw [e]
  apply (abs_sub _ _).trans
  gcongr
  apply (abs_add_le _ _).trans
  linarith

theorem robust_disk {S T : Set Point} (h : Convex ℝ T) {p q w : Point} (a : p ∈ S) (b : q ∈ S) (c : w ∈ S)
    {M ρ f : ℝ} (hf : 0 < f) (hf' : f ≤ 1) (hp : 0 < ρ) (s : ρ ≤ M)
    (hu : ‖q-p‖ ≤ M) (hv : ‖w-p‖ ≤ M) (vol : 100*ρ*M ≤ |wedge (q-p) (w-p)|)
    (matchV : ∀ x ∈ S, ∃ y ∈ T, ‖x-y‖ < f*ρ) :
    ∃ z, Metric.ball z ρ ⊆ T ∧ ‖z-p‖ ≤ 4*M ∧ ∀ x ∈ convexHull ℝ S, contract z f x ∈ interior T := by
  obtain ⟨p',ap,ep⟩ := matchV p a
  obtain ⟨q',aq,eq⟩ := matchV q b
  obtain ⟨w',aw,ew⟩ := matchV w c
  have fm : f*ρ ≤ ρ := mul_le_of_le_one_left hp.le hf'
  have hp' : ‖p'-p‖ ≤ ρ := by rw [norm_sub_rev]; exact ep.le.trans fm
  have edge (x y : Point) (e : ‖x-y‖ < f*ρ) :
      ‖(y-p')-(x-p)‖ ≤ 2*ρ := by
    rw [show y-p'-(x-p) = y-x-(p'-p) by abel]
    apply (norm_sub_le _ _).trans
    rw [norm_sub_rev y x]
    linarith
  have hq := edge q q' eq
  have hw := edge w w' ew
  have mh : 0 < M := hp.trans_le s
  have m : 0 ≤ 2*M := by positivity
  have d := determinant (M:=2*M) m (hu.trans (by linarith)) (hv.trans (by linarith))
    hq hw (by linarith)
  have good : 24*ρ*(3*M) < |wedge (q'-p') (w'-p')| := by linarith only [d,vol,mul_pos hp mh]
  have u : ‖q'-p'‖ ≤ 3*M := by linarith [norm_sub_norm_le (q'-p') (q-p)]
  have v : ‖w'-p'‖ ≤ 3*M := by linarith [norm_sub_norm_le (w'-p') (w-p)]
  have disk := ball h ap (by simpa using aq : p'+(q'-p') ∈ T)
    (by simpa using aw : p'+(w'-p') ∈ T) u v hp good
  refine ⟨_,disk,?_,transfer h hf hf' disk matchV⟩
  unfold centre
  rw [show p' + (1/3:ℝ) • (q'-p') + (1/3:ℝ) • (w'-p') - p =
    p'-p + (1/3:ℝ) • ((q'-p')+(w'-p')) by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/3)]
  linarith [norm_add_le (q'-p') (w'-p')]

theorem robust {S T : Set Point} (h : Convex ℝ T) {p q w : Point} (a : p ∈ S) (b : q ∈ S) (c : w ∈ S)
    {M ρ f : ℝ} (hf : 0 < f) (hf' : f ≤ 1) (hp : 0 < ρ) (s : ρ ≤ M)
    (hu : ‖q-p‖ ≤ M) (hv : ‖w-p‖ ≤ M) (vol : 100*ρ*M ≤ |wedge (q-p) (w-p)|)
    (matchV : ∀ x ∈ S, ∃ y ∈ T, ‖x-y‖ < f*ρ) :
    ∃ z ∈ T, ‖z-p‖ ≤ 4*M ∧ ∀ x ∈ convexHull ℝ S, contract z f x ∈ interior T := by
  obtain ⟨z,hz,k⟩ := robust_disk h a b c hf hf' hp s hu hv vol matchV
  exact ⟨z,hz (Metric.mem_ball_self hp),k⟩

end FreeNet.Distributed.Twelve.Inset
end
