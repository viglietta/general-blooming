import StripPositiveProduct
import SolverSampleShellKinematics
import DividerMotionDrawing

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open SaddleShell (UnitRange Point)
open SaddleShell.DividerMotion (Initial Joint Active)
open Real

theorem sine_bound (x : ℝ) : |sin x| ≤ |x| := by
  rcases le_total 1 |x| with h|h
  · exact (abs_sin_le_one x).trans h
  have b := pow_le_pow_of_le_one (abs_nonneg x) h (show 3 ≤ 5 by decide)
  have u := (abs_le.mp (sin_bound h))
  rcases le_total 0 x with t|t
  · rw [abs_of_nonneg t] at u b ⊢
    have j := pow_le_pow_of_le_one t (show x ≤ 1 by simpa [abs_of_nonneg t] using h) (show 1 ≤ 3 by decide)
    apply abs_le.mpr
    constructor <;> linarith only [u,b,j,t,pow_nonneg t 3]
  rw [abs_of_nonpos t] at u b ⊢
  have j := pow_le_pow_of_le_one (neg_nonneg.mpr t) (show -x ≤ 1 by simpa [abs_of_nonpos t] using h)
    (show 1 ≤ 3 by decide)
  apply abs_le.mpr
  constructor <;> linarith only [u,b,j,t,pow_nonneg (neg_nonneg.mpr t) 3]

theorem trig {x y : ℝ} :
    |sin x - sin y| ≤ |x-y| ∧ |cos x - cos y| ≤ |x-y| := by
  have h := sine_bound ((x-y)/2)
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
  constructor
  · rw [sin_sub_sin,abs_mul,abs_mul]
    have a := abs_cos_le_one ((x+y)/2)
    rw [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [h,mul_le_mul_of_nonneg_right a (abs_nonneg (sin ((x-y)/2)))]
  rw [cos_sub_cos,abs_mul,abs_mul]
  have a := abs_sin_le_one ((x+y)/2)
  norm_num
  linarith only [h,mul_le_mul_of_nonneg_right a (abs_nonneg (sin ((x-y)/2)))]

def clamp (x : ℝ) := max (4*π/9) (min π x)
def adjust (a : ℝ → ℝ) (b : ℝ) (u : ℝ) := clamp (a u + (b-a 0)*(1-u))

theorem clamp_range (x : ℝ) : clamp x ∈ Set.Icc (4*π/9) π :=
  ⟨le_max_left _ _,max_le (by linarith only [pi_pos]) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (h : x ∈ Set.Icc (4*π/9) π) : clamp x = x := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

theorem adjust_first (a : ℝ → ℝ) {b : ℝ} (p : Initial b) : adjust a b 0 = b := by
  simp only [adjust,sub_zero,mul_one,add_sub_cancel]
  exact clamp_eq ⟨p.1,p.2.le⟩

theorem adjust_last {a : ℝ → ℝ} (b : ℝ) (p : a 1 = π) : adjust a b 1 = π := by
  rw [adjust,p,sub_self,mul_zero,add_zero]
  exact clamp_eq ⟨by linarith only [pi_pos],le_rfl⟩

theorem adjust_bound {a : ℝ → ℝ} {u : ℝ} (b : ℝ) (t : u ∈ UnitRange)
    (h : a u ∈ Set.Icc (4*π/9) π) :
    |(adjust a b u-b) - (a u-a 0)| ≤ |b-a 0| := by
  have hu : 0 ≤ u := t.1
  have ht : 0 ≤ 1-u := sub_nonneg.mpr t.2
  unfold adjust clamp
  rcases le_total (a 0) b with k | k
  · have p := mul_nonneg (sub_nonneg.mpr k) hu
    have q := mul_nonneg (sub_nonneg.mpr k) ht
    rw [abs_of_nonneg (sub_nonneg.mpr k)]
    have lo : a u ≤ max (4*π/9) (min π (a u + (b-a 0)*(1-u))) :=
      le_max_of_le_right (le_min h.2 (by linarith only [q]))
    have hi : max (4*π/9) (min π (a u + (b-a 0)*(1-u))) ≤ a u + (b-a 0) :=
      max_le (by linarith only [k,h.1]) ((min_le_right _ _).trans (by linarith only [p]))
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi,k]⟩
  have p := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) hu
  have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) ht
  rw [abs_of_nonpos (sub_nonpos.mpr k)]
  have lo : a u + (b-a 0) ≤ max (4*π/9) (min π (a u + (b-a 0)*(1-u))) :=
    le_max_of_le_right (le_min (by linarith only [k,h.2]) (by linarith only [p]))
  have hi : max (4*π/9) (min π (a u + (b-a 0)*(1-u))) ≤ a u :=
    max_le h.1 ((min_le_right _ _).trans (by linarith only [q]))
  exact abs_le.mpr ⟨by linarith only [lo,k],by linarith only [hi]⟩

def blade (F : Frame) {a : ℝ → ℝ} (c : Continuous a) (e : a 1 = π)
    {b : ℝ} (p : Initial b) : Joint where
  frame := F.basis
  rigid := F.rigid
  start := b
  initial := p
  angle := adjust a b
  cont := by unfold adjust clamp; fun_prop
  zero := adjust_first a p
  finish := adjust_last b e

def support (F : Frame) {b : ℝ} (p : Initial b) : Joint where
  frame := F.basis
  rigid := F.rigid
  start := b
  initial := p
  angle u := b+(π-b)*u
  cont := by fun_prop
  zero := by ring
  finish := by ring

theorem support_range {b u : ℝ} (F : Frame) (p : Initial b) (t : u ∈ UnitRange) :
    (support F p).angle u ∈ Set.Icc b π := by
  have a := sub_nonneg.mpr p.2.le
  exact ⟨le_add_of_nonneg_right (mul_nonneg a t.1),
    by change b+(π-b)*u ≤ π; linarith only [mul_le_of_le_one_right a t.2]⟩

def rotate (F : Frame) (θ : ℝ) := spin F.origin F.z θ

theorem actual {F : Frame} {J : Joint} (e : J.frame = F.basis) (t u : ℝ) (P : Point) :
    J.rotate t false u P =
      coords ((rotate F (J.angle u-J.start)).move (point P)) := by
  apply J.frame.injective
  rw [Joint.rotate,Homeomorph.apply_symm_apply,e]
  exact (TriangleTree.Book.Jacket.Basis.radial F (J.angle u-J.start) (point P)).symm

theorem rotation_change {a d s α β : ℝ} {F G : Frame} (p : sep F.origin G.origin ≤ a)
    (q : sep F.z G.z ≤ d) (w : |α-β| ≤ s) :
    Change a d s (rotate F α) (rotate G β) :=
  ⟨spin_unit _ F.sz _,spin_unit _ G.sz _,p,q,(trig.1.trans w),(trig.2.trans w)⟩

#print axioms adjust_bound
#print axioms actual
#print axioms rotation_change
end SaddleMount.Strip.Positive
end
