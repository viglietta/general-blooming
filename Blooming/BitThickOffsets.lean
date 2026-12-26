import BitThickScale

namespace FreeNet.BitGrid
open SaddleKin SaddleShell
noncomputable section

def lengthV (p : SaddleKin.V) := Real.sqrt (SaddleKin.sq p)

theorem sq_length (p : SaddleKin.V) : lengthV p ^ 2 = SaddleKin.sq p :=
  Real.sq_sqrt (SaddleKin.sq_nn p)

theorem positiveV {p : SaddleKin.V} (h : 0 < SaddleKin.sq p) : 0 < lengthV p :=
  Real.sqrt_pos.mpr h

theorem dot_scale (p q : SaddleKin.V) (a : ℝ) : dot p (sm a q) = a*dot p q := by
  simp only [dot,sm]; ring
theorem dot_add (p q r : SaddleKin.V) : dot p (add q r) = dot p q + dot p r := by
  simp only [dot,add]; ring
theorem dot_comm (p q : SaddleKin.V) : dot p q = dot q p := by unfold dot; ring

theorem Vec.dot {p q : SaddleKin.V} {b c : ℕ} (hp : Vec b p) (hq : Vec c q) :
    Height (3*(b+c)+2) (SaddleKin.dot p q) :=
  (((hp.1.mul hq.1).add (hp.2.1.mul hq.2.1)).add (hp.2.2.mul hq.2.2)).mono (by omega)

def normalCost (b : ℕ) := 8*b+5

theorem normal_bits {b : ℕ} {p q r : SaddleKin.V} (hp : Vec b p) (hq : Vec b q) (hr : Vec b r) :
    Vec (normalCost b) (cross (sub q p) (sub r p)) :=
  ((hq.sub hp).cross (hr.sub hp)).mono (by unfold normalCost; omega)

def scalarCost (t b : ℕ) := shiftBits t 20 (6*b+2)

structure Offset (t b : ℕ) (d : SaddleKin.V) (k : ℕ) (high : Bool) where
  factor : ℝ
  positive : 0 < factor
  bits : Height (scalarCost t b) factor
  interval : if high then Over (margin t) k (factor * lengthV d)
             else Under (margin t) k (factor * lengthV d)

namespace Offset
variable {t b k : ℕ} {d : SaddleKin.V} {high : Bool}

def displacement (a : Offset t b d k high) := sm a.factor d
def distance (a : Offset t b d k high) := a.factor * lengthV d

theorem length (a : Offset t b d k high) : lengthV a.displacement = a.distance := by
  have h : lengthV a.displacement ^ 2 = a.distance ^ 2 := by
    rw [sq_length,distance,mul_pow,sq_length]
    simp only [displacement,SaddleKin.sq,dot,sm]
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg a.positive.le (Real.sqrt_nonneg _))).mp h

theorem construct (t : ℕ) (hd : Vec b d) (pos : 0 < SaddleKin.sq d) (hk : k ≤ 20)
    (high : Bool) : Nonempty (Offset t b d k high) := by
  have z := positiveV pos
  have q : Height (6*b+2) (lengthV d ^ 2) := by rw [sq_length]; exact hd.sq
  obtain ⟨l,u,hl,hu,a,c⟩ := bracket t k z q
  have le : shiftBits t k (6*b+2) ≤ scalarCost t b := by
    unfold scalarCost shiftBits precision
    gcongr
  have m := margin_range t
  have v := pow_pos m.1 k
  cases high
  · have p := (mul_pos (show 0 < 1-margin t^4 by linarith [quarter_power m]) v).trans_le a.1
    exact ⟨⟨l,pos_of_mul_pos_left p z.le,hl.mono le,a⟩⟩
  · exact ⟨⟨u,pos_of_mul_pos_left (v.trans_le c.1) z.le,hu.mono le,c⟩⟩

theorem bits_vec (a : Offset t b d k high) (hd : Vec b d) :
    Vec (scalarCost t b+b) a.displacement := hd.sm a.bits

theorem thickness (a : Offset t b d 20 true) :
    a.distance ∈ Set.Icc (margin t^20) (101/100 * margin t^20) := by
  have h : Over (margin t) 20 a.distance := a.interval
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right
    (by linarith [quarter_power (margin_range t)]) (pow_pos (margin_range t).1 _).le)⟩

theorem inset_control {e : SaddleKin.V} (r : Offset t b d 20 true) (f : Offset t b e 20 true)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (4*Real.pi/9) (5*Real.pi/9)) :
    4/5*margin t^20 < inset φ r.distance f.distance ∧
      inset φ r.distance f.distance < 13/10*margin t^20 :=
  inset_bounds (pow_pos (margin_range t).1 _) r.thickness f.thickness hφ

end Offset
end
end FreeNet.BitGrid
