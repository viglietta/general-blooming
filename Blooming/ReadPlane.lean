import Assembled
import WeakDisk

namespace FreeNet
noncomputable section
open SaddleKin SaddleShell Real

def radial (β r z : ℝ) : Point := (r*cos β,r*sin β,z)

def planeMove (f : ℝ → ℝ → Point) :=
  (∀ z, f 0 z = (0,0,z)) ∧
  (∀ r z u v, sqDist (f r z) (f u v) = (r-u)^2+(z-v)^2)

theorem planeMove.axial {f : ℝ → ℝ → Point} (h : planeMove f) (r z : ℝ) :
    (f r z).2.2 = z ∧ (f r z).1^2 + (f r z).2.1^2 = r^2 := by
  have a := h.2 r z 0 0
  have b := h.2 r z 0 1
  simp only [h.1,sqDist,sub_zero] at a b
  have e : (f r z).2.2 = z := by linarith
  rw [e] at a
  exact ⟨e,by linarith⟩

theorem planeMove.action {f : ℝ → ℝ → Point} (h : planeMove f) (r z : ℝ) :
    f r z = (r*(f 1 0).1,r*(f 1 0).2.1,z) := by
  obtain ⟨h1,h2⟩ := h.axial r z
  obtain ⟨eq,len⟩ := h.axial 1 0
  have dist := h.2 r z 1 0
  simp only [sqDist,h1,eq,sub_zero] at dist
  have norm : ((f r z).1-r*(f 1 0).1)^2 + ((f r z).2.1-r*(f 1 0).2.1)^2 = 0 := by
    linear_combination (1-r)*h2 + (r^2-r)*len + r * dist
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))) h1)

def circleMap (d : V) (b : Spin) (P : Point) : Point :=
  ((1 - sq d*b.2)*P.1 - √(sq d)*b.1*P.2.1,
    √(sq d)*b.1*P.1 + (1 - sq d*b.2)*P.2.1,P.2.2)

def extract (d : V) (β : ℝ) (P : Point) : Spin :=
  ((P.2.1*cos β - P.1*sin β)/√(sq d), (1-(P.1*cos β + P.2.1*sin β))/sq d)

theorem extract_cont (d : V) (β : ℝ) : Continuous (extract d β) := by
  unfold extract
  fun_prop

variable {d : V} {f : ℝ → ℝ → Point}

theorem components (hd : 0 < sq d) (β : ℝ) (P : Point) :
    √(sq d)*(extract d β P).1 = P.2.1*cos β-P.1*sin β ∧
    1-sq d*(extract d β P).2 = P.1*cos β+P.2.1*sin β := by
  simp only [extract]
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr hd).ne',mul_div_cancel₀ _ hd.ne']
  constructor <;> ring

theorem planeMove.extracted (h : planeMove f) (hd : 0 < sq d) (β : ℝ) :
    Spin.valid d (extract d β (f 1 0)) ∧
    ∀ r z, circleMap d (extract d β (f 1 0)) (radial β r z) = f r z := by
  let P := f 1 0
  have ⟨hs,hc⟩ := components hd β P
  have hn : P.1^2 + P.2.1^2 = 1 := by simpa [P] using (h.axial 1 0).2
  let b := extract d β P
  have hu : (√(sq d)*b.1)^2 + (1-sq d*b.2)^2 = 1 := by
    unfold b
    rw [hs,hc]
    linear_combination (cos β^2 + sin β^2)*hn + sin_sq_add_cos_sq β
  rw [mul_pow,sq_sqrt hd.le] at hu
  constructor
  · change b.1^2 + sq d*b.2^2 = 2*b.2
    apply mul_left_cancel₀ hd.ne'
    linarith
  · intro r z
    rw [h.action r z]
    change circleMap d (extract d β P) _ = (r*P.1,r*P.2.1,z)
    simp only [circleMap,radial,hs,hc,Prod.mk.injEq]
    refine ⟨?_,?_,trivial⟩
    · linear_combination r*P.1 * sin_sq_add_cos_sq β
    · linear_combination r*P.2.1 * sin_sq_add_cos_sq β

theorem radial_plane (β : ℝ) : planeMove (radial β) := by
  refine ⟨fun z => by simp [radial],?_⟩
  intro r z u v
  simp only [sqDist, radial]
  linear_combination (r-u)^2 * sin_sq_add_cos_sq β

end
end FreeNet
