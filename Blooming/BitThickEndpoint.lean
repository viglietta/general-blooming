import BitThickAngle

namespace FreeNet.BitGrid
open SaddleKin SaddleShell
noncomputable section

variable {t b : ℕ} {r f s j e : SaddleKin.V}

def alignment (s e : SaddleKin.V) := dot s e / (lengthV s * lengthV e)

structure Incident (t : ℕ) (s e : SaddleKin.V) : Prop where
  side : 0 < SaddleKin.sq s
  edge : 0 < SaddleKin.sq e
  angle : margin t ≤ alignment s e

theorem Incident.positive (h : Incident t s e) : 0 < dot s e :=
  by
    have x := (margin_range t).1.trans_le h.angle
    unfold alignment at x
    rwa [lt_div_iff₀ (mul_pos (positiveV h.side) (positiveV h.edge)),zero_mul] at x

theorem Incident.bounds (h : Incident t s e) : alignment s e ∈ Set.Icc (margin t) 1 :=
  ⟨h.angle,(div_le_one (mul_pos (positiveV h.side) (positiveV h.edge))).mpr
    ((le_abs_self _).trans (dot_le s e))⟩

variable (a : Offset t b r 20 true) (d : Offset t b f 20 true)
variable (m : Offset t b s 10 false)

def radial (s : SaddleKin.V) := dot s (commonShift a d) / (3*margin t^20 * lengthV s)

theorem radial_bound (h : Transverse r f) (hs : 0 < SaddleKin.sq s) :
    radial a d s ∈ Set.Icc (-1:ℝ) 1 := by
  have z := positiveV hs
  have mu := (margin_range t).1
  apply abs_le.mp
  rw [radial,abs_div,abs_of_pos (show 0 < 3*margin t^20*lengthV s by positivity)]
  exact (div_le_one (by positivity)).mpr (projection a d h s)

theorem shift_range (t : ℕ) :
    3*margin t^20 ∈ Set.Icc (0:ℝ) (margin t^10*margin t/20) := by
  have mu := margin_range t
  have pos := pow_pos mu.1 10
  rw [show margin t^20 = margin t^10 * margin t^10 by ring]
  exact ⟨by positivity,by linarith only [mul_lt_mul_of_pos_left (scale_separation mu).2 pos,mul_pos pos mu.1]⟩

theorem endpoint_bounds (h : Transverse r f) (hs : Incident t s e) (hj : Incident t j e) :
    let S := margin t^10
    let displacement := extension a d m e * lengthV e
    let adjacent := dot j (rear a d m e) / lengthV j
    S/2 < displacement ∧ displacement < 2*S/margin t ∧
      S*margin t/3 < adjacent ∧ adjacent < 3*S/margin t := by
  have pos := (margin_range t).1
  have ls := positiveV hs.side
  have lj := positiveV hj.side
  have le := positiveV hs.edge
  have ne := hs.positive
  have u : extension a d m e * lengthV e =
      (m.distance - 3*margin t^20 * radial a d s) / alignment s e := by
    rw [extension,Offset.distance,Offset.rhs,←sq_length,radial,alignment]
    field_simp
  have v : dot j (rear a d m e) / lengthV j =
      3*margin t^20 * radial a d j + extension a d m e * lengthV e * alignment j e := by
    rw [rear,dot_add,dot_scale,radial,alignment]
    field_simp
  have z : Under (margin t) 10 m.distance := m.interval
  dsimp only
  rw [v]
  exact (endpoint_shift (margin_range t) (pow_pos pos 10) (shift_range t) (shift_range t)
    z hs.bounds hj.bounds (radial_bound a d h hs.side) (radial_bound a d h hj.side) u).2

end
end FreeNet.BitGrid
