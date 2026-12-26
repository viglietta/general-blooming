import DividerSpineDisk
import PolygonOrthoSign

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddlePolygon SaddlePolygon.Ortho Real
open SaddleShell (Placement mix3)
open SaddleShell.DividerMotion (Initial Active)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r : ℝ} {d : Side} {R : Rail r} {x : Point}

def inclination (d : Side) (R : Rail r) := angle (axis d R) (rate d R)

namespace Sound
variable (H : Sound d R)

def sectionFrame : Frame where
  origin := hinge d R 0
  y := normalized (qDir (r^10))
  z := normalized (axis d R)
  sy := norm_unit (q_pos _)
  sz := norm_unit (one_pos.trans_le H.norm.1)
  orth := normal_perp (by
    cases d <;> simp only [axis,Side.axis,leftD,rightD,dot,qDir] <;> ring)

theorem height (P : Pt) :
    (H.sectionFrame.basis P).2.1 = depth r (Frame.xyz P) / √(sq (qDir (r^10))) :=
  frame_height H.sectionFrame (K:=r^10) (M:=1/r^3) rfl (hinge_q d R 0) P

theorem across (p : V) (h : depth r p = 0) :
    (H.sectionFrame.basis (coords p)).1 =
      (1/√(sq (qDir (r^10)))) * (1/√(sq (axis d R))) *
        ((1+2*(r^10)^2)*(line R.I R.A (d.Y p)-d.X p)) := by
  change dot (cross (normalized (qDir (r^10))) (normalized (axis d R))) (sub p (hinge d R 0)) = _
  rw [scaled_cross]
  exact congrArg (_ * ·) (cross_gap d (r^10) (1/r^3) R.I R.A 0 p h)

theorem nonnegative {p : V} (h : depth r p = 0) (s : d.X p ≤ line R.I R.A (d.Y p)) :
    0 ≤ (H.sectionFrame.basis (coords p)).1 := by
  rw [H.across p h]
  have he := sub_nonneg.mpr s
  positivity

theorem zero (t : ℝ) : (H.sectionFrame.basis (coords (hinge d R t))).1 = 0 := by
  rw [H.across _ (hinge_q d R t),(hinge_xy _ _ _).1,(hinge_xy _ _ _).2,sub_self,mul_zero,mul_zero]

theorem compare (a b : ℝ) (x : Point) :
    SaddleShell.turn 0 0 (inclination d R b-inclination d R a)
      (H.sectionFrame.basis (coords (move d R a x))) =
      H.sectionFrame.basis (coords (move d R b x)) :=
  H.sectionFrame.compare _ (norm_times (one_pos.trans_le H.norm.1)) _ _ _ _
    (one_pos.trans_le H.norm.1)

include H in
theorem flat_angle : inclination d R (flat d R) = π := phase_flat (one_pos.trans_le H.norm.1) _

include H in
theorem initial {q : ℝ} (e : 2*|q| ≤ r^10) :
    inclination d R q ∈ Set.Icc (4*π/9) (5*π/9) := by
  have k := H.plate.small
  obtain ⟨h,g⟩ := H.norm
  have hd := sq_sqrt (zero_le_one.trans h)
  have ha := sqrt_nonneg (sq (axis d R))
  have hl : 1 ≤ √(sq (axis d R)) := by nlinarith
  have hu : √(sq (axis d R)) ≤ 2 := by nlinarith
  have a : |√(sq (axis d R))*q| ≤ 1/50 := by
    rw [abs_mul,abs_of_nonneg ha]
    nlinarith [abs_nonneg q]
  have b : |rate d R / √(sq (axis d R))| ≤ 1/50 := by
    rw [abs_div,abs_of_nonneg ha,div_le_iff₀ (by linarith)]
    linarith [H.rate_bound]
  have m := abs_le.mp (small_atan a)
  have g' := abs_le.mp (small_atan b)
  unfold inclination angle
  constructor <;> linarith [pi_pos]

include H in
theorem injective (q : ℝ) : Function.Injective (fun x => coords (move d R q x)) := by
  intro a b h
  have e := (H.compare q 0 a).symm.trans ((congrArg (fun v =>
    SaddleShell.turn 0 0 (inclination d R 0-inclination d R q) (H.sectionFrame.basis v)) h).trans
      (H.compare q 0 b))
  have f := congrArg Frame.xyz (H.sectionFrame.basis.injective e)
  change move d R 0 a = move d R 0 b at f
  simp only [move,rotate,turn_origin] at f
  exact Prod.ext ((along d R a).1.symm.trans ((congrArg d.Y f).trans (along d R b).1))
    ((along d R a).2.symm.trans ((congrArg V.z f).trans (along d R b).2))

def slice : Slice where
  frame := H.sectionFrame
  space x := coords (move d R (flat d R) x)
  embedded := H.injective _
  planar x := by rw [H.height]; exact (congrArg (· / _) (H.coplanar x)).trans (zero_div _)
  affine p q u := by
    rw [← H.compare 0,← H.compare 0 _ p,← H.compare 0 _ q]
    simp only [move,rotate,turn_origin]
    have e : coords (lift d R (Ortho.mix p q u)) =
        mix3 (coords (lift d R p)) (coords (lift d R q)) u := by
      change coords (lift d R ((1-u) • p + u • q)) = _
      rw [blend d R _ _ _ _ (by ring)]
      rfl
    rw [e,basis_mix]
    ext <;> simp only [SaddleShell.turn,mix3] <;> ring

theorem negative (hx : x ∈ Panel R) : (H.slice.chart.f x).1 ≤ 0 := by
  change (H.sectionFrame.basis (coords (move d R (flat d R) x))).1 ≤ _
  rw [H.across _ (H.coplanar x)]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  rw [← sub_nonneg,(H.kinematics _ _).1]
  exact mul_nonneg (H.shallow hx).1 (by linarith only [H.flat_bound])

def place (q : ℝ) : Placement where
  f p := H.sectionFrame.basis.symm (SaddleShell.turn 0 0 (inclination d R q-π) (swap p))
  cont := by unfold SaddleShell.turn swap; fun_prop
  rigid p u := by
    rw [symm_rigid,SaddleShell.turn_rigid]
    simp only [SaddleShell.sqDist,swap]
    ring
  affine p u t := by rw [rotate_mix,symm_mix]

theorem place_read (q : ℝ) (x : Point) :
    (H.place q).f (H.slice.front x) = coords (move d R q x) := by
  apply H.sectionFrame.basis.injective
  have e := H.compare (flat d R) q x
  rw [H.flat_angle] at e
  have h : H.sectionFrame.basis (coords (move d R (flat d R) x)) =
      swap (H.slice.front x) := H.slice.read x
  rw [h] at e
  exact (Homeomorph.apply_symm_apply H.sectionFrame.basis _).trans e

theorem reflected (q : ℝ) (P : Pt) :
    Placement.reflected (inclination d R q) (H.sectionFrame.basis ((H.place q).f P)) =
      (-P.1,P.2.2,P.2.1) := by
  change Placement.reflected _ (H.sectionFrame.basis (H.sectionFrame.basis.symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  simp only [Placement.reflected,SaddleShell.inLeaf,SaddleShell.turn,swap,
    cos_sub,sin_sub,cos_pi,sin_pi,Prod.mk.injEq]
  refine ⟨?_,?_,trivial⟩
  · linear_combination -P.1 * sin_sq_add_cos_sq (inclination d R q)
  · linear_combination P.2.2 * sin_sq_add_cos_sq (inclination d R q)

#print axioms reflected
#print axioms place_read
#print axioms negative
end Sound
end FreeNet.Distributed.Twelve.Front
