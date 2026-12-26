import SolverBookDevelopment
import SolverSpineSeparate

noncomputable section
namespace TriangleTree.Book.Development
open FreeNet (Spin)
open SaddleKin (V coords point)
open SaddleShell (Placement Point mix3)
open TriangleTree.Blade.Joint (rotation chain chain_eq orbit)
open Crossing (transport)
open Attach (PageData)
open scoped Classical
set_option maxHeartbeats 235000
set_option synthInstance.maxSize 512
open Spine
variable {f g : Face}

structure Joint (f g : Face) : Prop where
  first : 0 < size f
  second : 0 < size g
  lo : g.lo = f.lo
  hi : g.hi = f.hi

def axis (f : Face) := point (edge f)
def origin (f : Face) := point f.hi

def flatten (f g : Face) : Spin :=
  (opening f g / normPair f g,(1 + cosine f g) / Spine.sq (edge f))

namespace Joint
variable (h : Joint f g)
include h

theorem equation :
    aligned f g ^ 2 + opening f g ^ 2 * Spine.sq (edge f) = normPair f g ^ 2 := by
  have e : edge g = edge f := by rw [edge,edge,h.lo,h.hi]
  rw [normPair,Real.sq_sqrt (mul_pos h.first h.second).le,size,size,e]
  exact circle _ _ _

theorem valid : Spin.valid (axis f) (flatten f g) := by
  let S := Spine.sq (edge f)
  let N := normPair f g
  have s : 0 < S := edge_pos h.first
  have n : 0 < N := norm_pos h.first h.second
  suffices ∀ a b : ℝ, a^2+b^2*S=N^2 →
      (b/N)^2+S*((1+a/N)/S)^2 = 2*((1+a/N)/S) from this _ _ h.equation
  intro a b e
  field_simp
  linarith only [e]

theorem real_part : 1-Spine.sq (edge f)*(flatten f g).2 = -cosine f g := by
  change 1-Spine.sq (edge f)*((1 + cosine f g)/Spine.sq (edge f)) = _
  rw [mul_comm,div_mul_cancel₀ _ (edge_pos h.first).ne']
  ring

def placement (h : Joint f g) := rotation (axis f) (origin f) (flatten f g) h.valid

theorem fixes (p : Point) (a : p = f.lo ∨ p = f.hi) : h.placement.f p = p := by
  have b (t : ℝ) :
      h.placement.f (coords (SaddleKin.add (origin f) (SaddleKin.sm t (axis f)))) =
        coords (SaddleKin.add (origin f) (SaddleKin.sm t (axis f))) :=
    Blade.Joint.spin_fixed (axis f) (origin f) (flatten f g) t
  rcases a with rfl|rfl
  · have e : coords (SaddleKin.add (origin f) (SaddleKin.sm 1 (axis f))) = f.lo := by
      ext <;> simp [origin,axis,edge,SaddleKin.add,SaddleKin.sm,coords,point]
    simpa only [e] using b 1
  have e : coords (SaddleKin.add (origin f) (SaddleKin.sm 0 (axis f))) = f.hi := by
    ext <;> simp [origin,SaddleKin.add,SaddleKin.sm,coords,point]
  simpa only [e] using b 0

end Joint

def action (e l : Point) (s t : ℝ) :=
  l + (s • wedge e l + t • wedge e (wedge e l))

theorem action_turn (e r l : Point) (s t : ℝ) :
    turn e r (action e l s t) =
      (1-Spine.sq e*t)*turn e r l + s*side e r l := by
  simp [action,turn,side,Spine.sq,ip,wedge]
  ring

theorem action_side (e r l : Point) (s t : ℝ) :
    side e r (action e l s t) =
      (1-Spine.sq e*t)*side e r l - s*Spine.sq e*turn e r l := by
  have c : wedge e (action e l s t) = action e (wedge e l) s t := by
    ext <;> simp [action,wedge] <;> ring
  have d : side e r (wedge e l) = -Spine.sq e*turn e r l := by
    unfold side turn Spine.sq ip wedge
    ring
  change ip (wedge e r) (wedge e (action e l s t)) = _
  rw [c]
  change turn e r (action e (wedge e l) s t) = _
  rw [action_turn,d]
  change (1-Spine.sq e*t)*side e r l + s*(-Spine.sq e*turn e r l) = _
  ring

namespace Joint
variable (h : Joint f g)

def result (h : Joint f g) := transport h.placement g

include h
theorem shared : h.result.lo = f.lo ∧ h.result.hi = f.hi := by
  change h.placement.f g.lo = _ ∧ h.placement.f g.hi = _
  rw [h.lo,h.hi]
  exact ⟨h.fixes _ (.inl rfl),h.fixes _ (.inr rfl)⟩

private theorem radial_result :
    radial h.result = action (edge f) (radial g) (flatten f g).1 (flatten f g).2 := by
  have e := h.shared.2
  rw [radial,e]
  change coords (SaddleKin.add (point f.hi)
    (SaddleKin.transform (axis f) (flatten f g).1 (flatten f g).2
      (SaddleKin.sub (point g.apex) (point f.hi)))) - f.hi = _
  rw [radial,h.hi]
  change f.hi + action (edge f) (g.apex-f.hi) (flatten f g).1 (flatten f g).2 - f.hi = _
  exact add_sub_cancel_left _ _

theorem opened : opening f h.result = 0 ∧ aligned f h.result < 0 := by
  rw [opening,aligned,radial_result h,action_turn,action_side,h.real_part]
  have n := norm_pos h.first h.second
  change -cosine f g * opening f g + (opening f g / normPair f g)*aligned f g = 0 ∧
    -cosine f g * aligned f g - (opening f g / normPair f g)*Spine.sq (edge f)*opening f g < 0
  unfold cosine
  constructor
  · ring
  have d := h.equation
  apply lt_of_eq_of_lt _ (neg_neg_of_pos n)
  field_simp
  linarith only [d]

#print axioms valid
#print axioms shared
#print axioms opened
end Joint
end TriangleTree.Book.Development
