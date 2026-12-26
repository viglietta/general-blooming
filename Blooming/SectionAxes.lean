import SectionTurn

noncomputable section
namespace SaddleKin
open Real

def normalized (v : V) := sm (1/√(sq v)) v

theorem norm_unit {v : V} (hv : 0 < sq v) : sq (normalized v) = 1 := by
  have h (c : ℝ) : sq (sm c v) = c^2 * sq v := by
    simp only [sq,dot,sm]; ring
  rw [normalized,h,div_pow,one_pow,sq_sqrt hv.le]
  exact one_div_mul_cancel hv.ne'

theorem norm_times {v : V} (hv : 0 < sq v) : v = sm (√(sq v)) (normalized v) := by
  have h := sqrt_pos.mpr hv
  ext <;> simp only [normalized,sm] <;> field_simp

theorem normal_perp {v w : V} (h : dot v w = 0) : dot (normalized v) (normalized w) = 0 := by
  rw [normalized,normalized,Frame.scalar,Frame.flip,Frame.scalar,Frame.flip w,h,mul_zero,mul_zero]

theorem q_pos (K : ℝ) : 0 < sq (qDir K) := by
  simp only [sq,dot,qDir]
  nlinarith [sq_nonneg K]

namespace Side
variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ) {i : ℕ}

theorem perpendicular (j : ℕ) : dot (qDir K) (d.Dvec s j) = 0 := by
  cases d <;> simp only [Dvec,axis,leftD,rightD,dot,qDir] <;> ring

def frame (hi : 1 ≤ i) (hn : (i:ℝ) ≤ n) : Frame where
  origin := d.centerPt s i (center n T i)
  y := normalized (qDir K)
  z := normalized (d.Dvec s i)
  sy := norm_unit (q_pos K)
  sz := norm_unit (zero_lt_one.trans_le (d.norm_axis s hi hn).1)
  orth := normal_perp (d.perpendicular s i)

theorem change_of_basis (hi : 1 ≤ i) (hn : (i:ℝ) ≤ n) (p : V) (a b : ℝ) :
    let F := d.frame s hi hn
    SaddleShell.turn 0 0 (d.opening s i b - d.opening s i a)
        (F.basis (coords (d.rotate s i a p))) = F.basis (coords (d.rotate s i b p)) := by
  have pos := zero_lt_one.trans_le (d.norm_axis s hi hn).1
  exact (d.frame s hi hn).compare (d.Dvec s i) (norm_times pos) p a b (d.tiltRate s i) pos

end Side
end SaddleKin

namespace FreeNet
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def axisFrame (i : Pin E V) : Frame :=
  (side i).frame (sc E V) (range i).1 (range i).2

theorem exact_turn (i : Pin E V) (a b : Pin E V → ℝ) (y z : ℝ) :
    let H := (axisFrame i).basis
    SaddleShell.turn 0 0 (incl b i - incl a i)
        (H (coords (moved (asSpin a) i y z))) =
      H (coords (moved (asSpin b) i y z)) := by
  intro H
  rw [placement,placement]
  exact (side i).change_of_basis (sc E V) (range i).1 (range i).2 (original i y z) (a i) (b i)

#print axioms FreeNet.exact_turn
end FreeNet
