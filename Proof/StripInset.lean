import StripRobustPlane

noncomputable section
namespace FreeNet.Distributed.Twelve.Inset
open SaddlePolygon
open scoped Classical
set_option maxHeartbeats 420000

def wedge (u v : Point) := u.1*v.2-u.2*v.1
def centre (p u v : Point) := p + ((1:ℝ)/3) • u + ((1:ℝ)/3) • v

theorem wedge_le (u v : Point) : |wedge u v| ≤ 2*‖u‖*‖v‖ := by
  have fst (w : Point) : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have snd (w : Point) : |w.2| ≤ ‖w‖ := by simpa using norm_snd_le w
  have a := mul_le_mul (fst u) (snd v) (abs_nonneg _) (norm_nonneg _)
  have b := mul_le_mul (snd u) (fst v) (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul] at a b
  unfold wedge
  linarith only [abs_sub (u.1*v.2) (u.2*v.1),a,b]

theorem resolve (u v w : Point) (d : wedge u v ≠ 0) :
    (wedge w v / wedge u v) • u + (wedge u w / wedge u v) • v = w := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold wedge <;> ring

theorem triangle {S : Set Point} (h : Convex ℝ S) {p u v : Point}
    (a : p ∈ S) (b : p+u ∈ S) (c : p+v ∈ S)
    {s t : ℝ} (hs : |s| ≤ 1/12) (ht : |t| ≤ 1/12) :
    centre p u v + (s • u + t • v) ∈ S := by
  obtain ⟨hsl,hsr⟩ := abs_le.mp hs
  obtain ⟨htl,htr⟩ := abs_le.mp ht
  have A := h a b (show 0 ≤ 1-2*(1/3+s) by linarith)
    (show 0 ≤ 2*(1/3+s) by linarith) (by ring)
  have B := h a c (show 0 ≤ 1-2*(1/3+t) by linarith)
    (show 0 ≤ 2*(1/3+t) by linarith) (by ring)
  have C := h A B (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  convert C using 1
  unfold centre
  module

theorem ball {S : Set Point} (h : Convex ℝ S) {p u v : Point}
    (a : p ∈ S) (b : p+u ∈ S) (c : p+v ∈ S)
    {ρ M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hp : 0 < ρ) (d : 24*ρ*M < |wedge u v|) :
    Metric.ball (centre p u v) ρ ⊆ S := by
  have m := (norm_nonneg u).trans hu
  have hd : 0 < |wedge u v| := lt_of_le_of_lt (by positivity) d
  intro x hx
  let w := x-centre p u v
  have H : ‖w‖ ≤ ρ := (show ‖w‖ < ρ from by simpa [w,Metric.mem_ball,dist_eq_norm] using hx).le
  have s : |wedge w v / wedge u v| ≤ 1/12 := by
    rw [abs_div,div_le_iff₀ hd]
    have E := (wedge_le w v).trans (mul_le_mul (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2))
      hv (norm_nonneg _) (by positivity))
    linarith
  have t : |wedge u w / wedge u v| ≤ 1/12 := by
    rw [abs_div,div_le_iff₀ hd]
    have E := (wedge_le u w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      H (norm_nonneg _) (by positivity))
    linarith
  have y := triangle h a b c s t
  rwa [resolve u v w (abs_pos.mp hd),show centre p u v + w = x by unfold w; abel] at y

end FreeNet.Distributed.Twelve.Inset
end
