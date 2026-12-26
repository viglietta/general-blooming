import BitThickOffsets

namespace FreeNet.BitGrid
open SaddleKin
noncomputable section

variable {t b : ℕ} {r f s : SaddleKin.V}

def gram (r f : SaddleKin.V) := SaddleKin.sq r * SaddleKin.sq f - dot r f ^ 2

def coefficient (r f : SaddleKin.V) (u v : ℝ) :=
  (u * SaddleKin.sq f - v * dot r f) / gram r f

def intersect (r f : SaddleKin.V) (u v : ℝ) :=
  add (sm (coefficient r f u v) r) (sm (coefficient f r v u) f)

theorem intersect_ok (h : gram r f ≠ 0) (u v : ℝ) :
    dot r (intersect r f u v) = u ∧ dot f (intersect r f u v) = v := by
  have e : gram f r = gram r f := by rw [gram,gram,dot_comm f,mul_comm]
  simp only [intersect,dot_add,dot_scale,coefficient,e,dot_comm f r]
  change _ * SaddleKin.sq r + _ * dot r f = u ∧ _ * dot r f + _ * SaddleKin.sq f = v
  constructor <;> field_simp <;> unfold gram <;> ring

def intersectionCost (b c : ℕ) := 4*c+74*b+29

theorem intersect_bits {u v : ℝ} {c : ℕ} (hr : Vec b r) (hf : Vec b f)
    (hu : Height c u) (hv : Height c v) :
    Vec (intersectionCost b c) (intersect r f u v) := by
  have side {r f : SaddleKin.V} {u v : ℝ} (a : Vec b r) (d : Vec b f)
      (p : Height c u) (q : Height c v) :
      Height (2*c+36*b+14) (coefficient r f u v) := by
    have m := a.dot d
    have n := (p.mul d.sq).sub (q.mul m)
    have g := (a.sq.mul d.sq).sub (m.pow 2)
    exact (n.div g).mono (by omega)
  exact ((hr.sm (side hr hf hu hv)).add (hf.sm (side hf hr hv hu))).mono
    (by unfold intersectionCost; omega)

def rhsCost (t b : ℕ) := scalarCost t b + (6*b+2)
def hingeCost (t b : ℕ) := intersectionCost b (rhsCost t b)

namespace Offset
variable {k : ℕ} {high : Bool}

def rhs (a : Offset t b r k high) := a.factor * SaddleKin.sq r
theorem rhs_bits (a : Offset t b r k high) (hr : Vec b r) :
    Height (rhsCost t b) a.rhs := a.bits.mul hr.sq
theorem rhs_eq (a : Offset t b r k high) : a.rhs = dot r a.displacement := by
  rw [displacement,dot_scale]
  rfl
end Offset

variable (a : Offset t b r 20 true) (d : Offset t b f 20 true)

def commonShift := intersect r f a.rhs d.rhs

theorem common_bits (hr : Vec b r) (hf : Vec b f) :
    Vec (hingeCost t b) (commonShift a d) :=
  intersect_bits hr hf (a.rhs_bits hr) (d.rhs_bits hf)

variable {high : Bool} (m : Offset t b s 10 high)

def extension (e : SaddleKin.V) := (m.rhs - dot s (commonShift a d))/dot s e
def rear (e : SaddleKin.V) := add (commonShift a d) (sm (extension a d m e) e)

def rearCost (t b : ℕ) := 4*hingeCost t b + 10*b + rhsCost t b + 6

theorem rear_bits {e : SaddleKin.V} (hr : Vec b r) (hf : Vec b f)
    (hs : Vec b s) (he : Vec b e) : Vec (rearCost t b) (rear a d m e) := by
  have z := common_bits a d hr hf
  have x := ((m.rhs_bits hs).sub (hs.dot z)).div (hs.dot he)
  exact (z.add (he.sm x)).mono (by unfold rearCost; omega)

theorem rear_ok {e : SaddleKin.V} (h : gram r f ≠ 0)
    (hr : dot r e = 0) (hf : dot f e = 0) (hs : dot s e ≠ 0) :
    dot r (rear a d m e) = a.rhs ∧ dot f (rear a d m e) = d.rhs ∧
      dot s (rear a d m e) = m.rhs := by
  have eq := intersect_ok h a.rhs d.rhs
  simp only [rear,extension,commonShift,dot_add,dot_scale,hr,hf,eq.1,eq.2,
    mul_zero,add_zero,div_mul_cancel₀ _ hs]
  exact ⟨trivial,trivial,by ring⟩

end
end FreeNet.BitGrid
