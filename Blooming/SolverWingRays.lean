import AcyclicRay
import Kinematics

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

structure Rays where
  v : ℕ → V
  r : ℕ → ℝ
  positive : ∀ i, 0 < r i
  norm : ∀ i, SaddleKin.sq (v i) = r i ^ 2
  head : v 0 = ⟨r 0,0,0⟩

namespace Rays
variable (p : Rays)

def unit (i : ℕ) := sm (p.r i)⁻¹ (p.v i)

theorem sq_sm (a : ℝ) (v : V) : SaddleKin.sq (sm a v) = a^2 * SaddleKin.sq v := by
  simp only [SaddleKin.sq,dot,sm]
  ring

theorem length_one (i : ℕ) : SaddleKin.sq (p.unit i) = 1 := by
  rw [unit,sq_sm,p.norm,← mul_pow,inv_mul_cancel₀ (p.positive i).ne',one_pow]

theorem first : p.unit 0 = ⟨1,0,0⟩ := by
  rw [unit,p.head]
  simp [sm,(p.positive 0).ne']

def fan : Fan where
  along i := (p.unit i).x
  up i := (p.unit i).y
  side i := (p.unit i).z
  chord i := Real.sqrt (SaddleKin.sq (sub (p.unit (i+1)) (p.unit i)))
  start := by simp [first]
  unit i := by simpa only [SaddleKin.sq,dot,pow_two] using p.length_one i
  pos _ := Real.sqrt_nonneg _
  step i := by rw [Real.sq_sqrt (sq_nn _)]; simp only [SaddleKin.sq,dot,pow_two,sub]

def rigid (q : Rays) : Prop :=
  (∀ i, SaddleKin.sq (p.v i) = SaddleKin.sq (q.v i)) ∧
    ∀ i, SaddleKin.sq (sub (p.v (i+1)) (p.v i)) = SaddleKin.sq (sub (q.v (i+1)) (q.v i))

variable {p q : Rays}

theorem rigid.radius (h : p.rigid q) (i : ℕ) : p.r i = q.r i := by
  have e := h.1 i
  rw [p.norm,q.norm] at e
  exact le_antisymm (le_of_sq_le_sq e.le (q.positive i).le)
    (le_of_sq_le_sq e.ge (p.positive i).le)

theorem scaled (a b : ℝ) (u v : V) :
    SaddleKin.sq (sub (sm a u) (sm b v)) =
      (a^2-a*b)*SaddleKin.sq u + (b^2-a*b)*SaddleKin.sq v + a*b*SaddleKin.sq (sub u v) := by
  simp only [SaddleKin.sq,dot,sm,sub]
  ring

theorem rigid.chords (h : p.rigid q) : p.fan.chord = q.fan.chord := by
  funext i
  simp only [fan,unit,scaled,h.radius,h.1,h.2]

#print axioms rigid.chords
end Rays
end TriangleTree
