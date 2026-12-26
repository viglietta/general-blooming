import StripGraphCover

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {r : ℝ} {C : Set Point} {L G : Line}

theorem extrapolate (s : Pair.Small r) (back : ∀ p ∈ C, G.map p.2 = p)
    {z : XY} (d : Metric.ball z (r^41) ⊆ strip C L r)
    {x : XY} (hx : ‖x-z‖ ≤ 20*GuardChord.reach r) :
    |G.eval x-L.eval x| ≤ 3*r^57 := by
  have hr := s.pos
  have a (y : XY) (m : y ∈ Metric.ball z (r^41)) : |G.eval y - L.eval y| ≤ r^140 := by
    obtain ⟨w,b,e⟩ := d m
    have pw : G.eval y = w := congrArg Prod.fst (back _ b)
    rwa [pw]
  have y : z + r^83 • (x-z) ∈ Metric.ball z (r^41) := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (pow_pos hr 83).le)
    rw [show r^83*(20*GuardChord.reach r) = 20*r^43 by unfold GuardChord.reach;field_simp <;> ring]
    linarith only [s.drop 43 41,pow_pos hr 41]
  have base := a _ (Metric.mem_ball_self (pow_pos hr _))
  have w := a _ y
  rw [Line.linear,Line.linear] at w
  have k : r^83 ≤ 1 := by linarith only [s.drop 83 0]
  have b := mul_le_mul_of_nonneg_left k (pow_pos hr 140).le
  have v := Pair.abs_prod (abs_of_pos (pow_pos hr 83)).le base
  apply le_of_mul_le_mul_left _ (pow_pos hr 83)
  rw [show r^83 * (3*r^57) = 3*r^140 by ring,← abs_of_pos (pow_pos hr 83),←abs_mul]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp base,abs_le.mp w,abs_le.mp v,b]

theorem projected (s : Pair.Small r) (h : gentle L) (back : ∀ p ∈ C, G.map p.2 = p)
    {z : XY} (d : Metric.ball z (r^41) ⊆ strip C L r) (b : ‖z‖ ≤ 18*GuardChord.reach r)
    (x : XY) (hx : ‖x‖ ≤ GuardChord.reach r) :
    gap (G.map (Inset.contract z (r^100) x)) (L.map x) ≤ r^51/2 := by
  let y := Inset.contract z (r^100) x
  have hr := s.pos
  have big := reach_big s
  have e : ‖y-x‖ ≤ 19*r^60 := by
    refine (Inset.drift z (pow_pos hr 100).le x).trans ?_
    rw [show 19*r^60 = r^100*(18*GuardChord.reach r+GuardChord.reach r) by
      unfold GuardChord.reach;field_simp <;> ring]
    exact mul_le_mul_of_nonneg_left (add_le_add b hx) (pow_pos hr _).le
  have m : ‖y-z‖ ≤ 20*GuardChord.reach r := by
    rw [show y-z = y-x + (x-z) by abel]
    linarith only [norm_add_le (y-x) (x-z),norm_sub_le x z,e,hx,b,s.drop 60 0,big]
  have a := extrapolate s back d m
  have c := slope_bound h y x
  have j : |G.eval y-L.eval x| ≤ r^51/4 := by
    rw [abs_le]
    constructor <;> linarith only [e,abs_le.mp c,abs_le.mp a,s.drop 57 51,s.drop 60 51,pow_pos hr 51]
  have k : ‖y-x‖ ≤ r^51/4 := by linarith only [e,s.drop 60 51,pow_pos hr 51]
  change gap (G.map y) (L.map x) ≤ r^51/2
  apply (sq_le_sq₀ (nn _ _) (by positivity)).mp
  have p {a : ℝ} (u : |a| ≤ r^51/4) : a^2 ≤ (r^51/4)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr u |>
    (fun h => by rwa [sq_abs] at h)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at k
  rw [square]
  simp only [sqDist,Line.map]
  linarith only [p j,p k.1,p k.2,sq_nonneg (r^51)]

end FreeNet.Distributed.Twelve.Hinge.Graph
end
