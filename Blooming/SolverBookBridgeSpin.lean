import SolverBookDevelopFrame
import ShellDock

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

open Blade.Joint (ContinuousAtPoints)

def sweep (x y a b θ : ℝ) : Placement where
  f P := (a+(P.1-x)*cos θ-(P.2.1-y)*sin θ,
    b+(P.1-x)*sin θ+(P.2.1-y)*cos θ,P.2.2)
  cont := by fun_prop
  rigid P Q := by
    simp only [sqDist]
    linear_combination ((P.1-Q.1)^2 + (P.2.1-Q.2.1)^2) * sin_sq_add_cos_sq θ
  affine P Q w := by ext <;> simp [mix3] <;> ring

inductive Layer
  | front | back | side

def lower (S t u : ℝ) := if u ≤ 1 then 0 else γ S t u - tilt S t
def upper (S t u : ℝ) := if u ≤ 1 then -β S t u else γ S t u - π

def pose (S t : ℝ) : Layer → ℝ → Placement
  | .front, _ => Clear.unaltered
  | .back, u => sweep S t (rearPath S t 0 u).1 (rearPath S t 0 u).2 (upper S t u)
  | .side, u => sweep 0 0 0 0 (lower S t u)

theorem continuous_lower (S t : ℝ) : Continuous (lower S t) := by
  unfold lower γ
  refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
  intro x e
  change x = 1 at e
  rw [e]; ring

theorem continuous_upper (S t : ℝ) : Continuous (upper S t) := by
  unfold upper β γ
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x e
  change x = 1 at e
  rw [e]; ring

theorem pose_cont (h : 0 < S) (t : ℝ) (l : Layer) :
    ContinuousAtPoints (pose S t l) := by
  intro P
  have a := continuous_upper S t
  have b := continuous_lower S t
  have r := (continuous_bridge h t 0 0).1
  cases l <;> simp only [pose,sweep] <;> fun_prop

theorem pose_zero (S t : ℝ) (l : Layer) (P : Point) : (pose S t l 0).f P = P := by
  cases l
  · rfl
  · simp [pose,sweep,(bridge_ends S t 0 0).1,upper,β]
  simp [pose,sweep,lower]

theorem pose_rear (k : 0 < t) {P : Point} (v : P.2.1 = t) (S u : ℝ) :
    (pose S t .back u).f P = Dock.last S t P u := by
  rw [Dock.rear k v]
  simp only [pose,sweep,upper,v,sub_self,zero_mul,sub_zero,add_zero,rearPath]
  split
  · ext <;> simp [release_formula] <;> ring
  ext <;> simp [land,ray,cos_sub,sin_sub] <;> ring

private theorem roll (r p v w : ℝ) :
    p*(r*cos w)*cos (v-w) - p*(r*sin w)*sin (v-w) = p*r*cos v ∧
    p*(r*cos w)*sin (v-w) + p*(r*sin w)*cos (v-w) = p*r*sin v := by
  rw [cos_sub,sin_sub]
  constructor
  · linear_combination p*r*cos v * sin_sq_add_cos_sq w
  linear_combination p*r*sin v * sin_sq_add_cos_sq w

theorem pose_side (h : 0 < S) (k : 0 < t) {P : Point} (r : p ∈ UnitRange)
    (a : P.1 = p*S) (b : P.2.1 = p*t) (u : ℝ) :
    (pose S t .side u).f P = Dock.last S t P u := by
  rw [Dock.strip k r a b]
  simp only [pose,sweep,a,b,sub_zero,zero_add,lower,bridgePath]
  split
  · simp
  have g := roll (spanLen S t) p (γ S t u) (tilt S t)
  obtain ⟨c,d⟩ := tilt_components h t
  rw [c,d] at g
  simp only [ray,zero_add]
  exact Prod.ext g.1 (Prod.ext g.2 rfl)

#print axioms pose_cont
#print axioms pose_rear
#print axioms pose_side
end TriangleTree.Book.BridgeMotion
