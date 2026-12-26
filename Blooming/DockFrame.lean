import SectionFit
import ShellLanding

noncomputable section
namespace SaddleKin
open Real

def across : V := ⟨-1,-1,0⟩
theorem across_length : sq across = 2 := by norm_num [sq,dot,across]

theorem perpendicular (K : ℝ) : dot across (qDir K) = 0 := by
  simp only [across,qDir,dot]
  ring

def frontN := normalized across
def upN (K : ℝ) := normalized (qDir K)
def acrossOrigin (T M : ℝ) : V := ⟨-17*T/20,-17*T/20,M⟩

def dockFrame (T M K : ℝ) : Frame where
  origin := acrossOrigin T M
  y := upN K
  z := cross frontN (upN K)
  sy := norm_unit (q_pos K)
  sz := by
    have hp : 0 < sq across := by rw [across_length]; norm_num
    rw [Frame.cross_length,frontN,upN,norm_unit hp,norm_unit (q_pos K),
      normal_perp (perpendicular K)]
    norm_num
  orth := by simp only [dot,cross]; ring

theorem dock_x (T M K : ℝ) : (dockFrame T M K).x = frontN := by
  have h (a b : V) : cross b (cross a b) = sub (sm (sq b) a) (sm (dot a b) b) := by
    ext <;> simp only [dot,cross,sm,sub,sq] <;> ring
  change cross (upN K) (cross frontN (upN K)) = frontN
  rw [h,show sq (upN K) = 1 from norm_unit (q_pos K),
      show dot frontN (upN K) = 0 from normal_perp (perpendicular K)]
  ext <;> simp only [sm,sub,zero_mul,one_mul,sub_zero]

theorem dock_dist (T M K : ℝ) (P : Frame.Pt) :
    ((dockFrame T M K).basis P).1 = (-17*T/10 - (P.1 + P.2.1))/√2 := by
  change dot (dockFrame T M K).x (sub (Frame.xyz P) (acrossOrigin T M)) = _
  rw [dock_x,frontN,normalized,across_length]
  simp only [dot,sm,sub,Frame.xyz,acrossOrigin,across]
  ring

theorem frame_height (F : Frame) {K M : ℝ} (eq : F.y = upN K) (on : Q M K F.origin = 0)
    (P : Frame.Pt) : (F.basis P).2.1 = Q M K (Frame.xyz P) / √(sq (qDir K)) := by
  change dot F.y (sub _ _) = _
  rw [eq,upN,normalized,Frame.flip,Frame.scalar,Frame.flip]
  have h (u : V) : dot (qDir K) (sub u F.origin) = Q M K u - Q M K F.origin := by
    simp only [dot,qDir,sub,Q]; ring
  rw [h,on]
  ring

end SaddleKin

namespace FreeNet
open SaddleKin SaddleShell Real Set
variable {E V : Type} [Fintype E] [Fintype V]
def landing (E V : Type) [Fintype E] [Fintype V] :=
  dockFrame (1/(rho E V)^40) (1/(rho E V)^3) ((rho E V)^10)

theorem shared_level (i : Pin E V) (P : Point) :
    ((landing E V).basis P).2.1 = ((axisFrame i).basis P).2.1 := by
  have hr : Q (1/(rho E V)^3) ((rho E V)^10) (landing E V).origin = 0 := by
    simp [landing,dockFrame,acrossOrigin,Q]
  have hl : Q (1/(rho E V)^3) ((rho E V)^10) (axisFrame i).origin = 0 :=
    (side i).hinge_q (sc E V) (ix i) _
  rw [frame_height _ rfl hr,frame_height _ rfl hl]

theorem landing_gap (G : Network E V) (j₀ : V) (i : Pin E V) (P : Point)
    (h : P ∈ front G j₀ (asSpin flat) i) :
    ((landing E V).basis P).1 ≤ -(rho E V)^47 := by
  have hh := sc E V
  have big : 5 ≤ 1/(rho E V)^40 := by linarith [hh.big,hh.tall]
  have small : rho E V ^ 47 ≤ 1 :=
    pow_le_one₀ (tiny E V).pos.le (by linarith [(tiny E V).tiny])
  have lb : -(6/5)*(1/(rho E V)^40) ≤ P.1+P.2.1 := by
    obtain ⟨⟨y,z⟩,hy,rfl⟩ := h
    simp only [coords,placement]
    exact SaddleKin.Side.front_low (sc E V) (side i) (range i).1 (range i).2 (short_index i)
      (tall_mount E V) (as_panel hy) _
  have hs : √2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [landing,dock_dist,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right small (sqrt_nonneg 2)]

end FreeNet
