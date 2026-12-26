import GateGeo

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Spine
open TriangleTree.Blade.Joint (starts)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open Set FiniteDrawing
open FanSample.Deck (vertices)
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

def Blend (w : Point → ℝ) := ∀ (x y : Point) (a b : ℝ), a+b=1 →
    w (a • x + b • y) = a * w x + b * w y

theorem blend_side (p e r : Point) : Blend (fun x => side e r (x-p)) := by
  intro x y a b h
  have e' : a • x + b • y - p = a • (x-p) + b • (y-p) := by
    rw [smul_sub,smul_sub]
    have t : a • p + b • p = p := by rw [←add_smul,h,one_smul]
    linear_combination (norm := module) t
  dsimp only
  rw [e']
  generalize x-p = X
  generalize y-p = Y
  simp only [side,ip,wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem area_swap (p q : Point) : area p q = area q p := by
  simp only [lagrange,ip]
  ring

theorem side_zero (p q : Point) : side p q 0 = 0 := by simp [side,wedge,ip]

theorem side_self (p q : Point) : side p q p = 0 := by
  simp only [side,wedge,ip]
  ring

def read (f : Face) (A L H : ℝ) (x : Point) :=
    (A-H) * side (edge f) (radial f) (x-f.hi) +
    (L-H) * side (radial f) (edge f) (x-f.hi) +
    H * Spine.size f

theorem blend_read (f : Face) (A L H : ℝ) : Blend (read f A L H) := by
  intro x y a b h
  unfold read
  have r := blend_side f.hi (edge f) (radial f) x y a b h
  have s := blend_side f.hi (radial f) (edge f) x y a b h
  dsimp only at r s
  rw [r,s]
  linear_combination -H * Spine.size f * h

theorem weights (f : Face) (A L H : ℝ) :
    read f A L H f.apex = A * Spine.size f ∧
    read f A L H f.lo = L * Spine.size f ∧ read f A L H f.hi = H * Spine.size f := by
  have x (e r : Point) : side e r r = area e r := rfl
  unfold read
  rw [show f.apex - f.hi = radial f from rfl,show f.lo - f.hi = edge f from rfl,side_self,side_self,x,x,area_swap (radial f),sub_self,side_zero,side_zero]
  unfold Spine.size
  constructor
  · ring
  constructor <;> ring

theorem scores {f : Face} (d : 0 < Spine.size f) (T : Set Point) :
    ∃ w : Point → ℝ, Blend w ∧ ∀ x ∈ vertices f, 0 ≤ w x ∧ (w x = 0 ↔ x ∈ T) := by
  let r := fun x => if x ∈ T then (0:ℝ) else 1
  have a (p : Point) : 0 ≤ r p * Spine.size f ∧ (r p * Spine.size f = 0 ↔ p ∈ T) := by
    by_cases e : p ∈ T <;> simp [r,e,d.le,d.ne']
  obtain ⟨x,y,z⟩ := weights f (r f.apex) (r f.lo) (r f.hi)
  refine ⟨_, blend_read f (r f.apex) (r f.lo) (r f.hi),?_⟩
  rintro _ (rfl|rfl|rfl)
  · rw [x];exact a _
  · rw [y];exact a _
  rw [z];exact a _

#print axioms scores
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
