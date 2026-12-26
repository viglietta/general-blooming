import SolverDeformPrice

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} {p q : α → Point} {s : ℝ}

variable [Fintype α] {δ : ℝ}

def distanceFactor (p q : α → Point) (δ : ℝ) :=
  δ / (1+δ) / budget p q

def adjusted (p q : α → Point) (δ : ℝ) :=
  interpolate p q (distanceFactor p q δ)

theorem factor (p q : α → Point) (h : 0 < δ) :
    0 < distanceFactor p q δ ∧ distanceFactor p q δ * budget p q < 1 ∧
    distanceFactor p q δ * budget p q < δ := by
  have a := (budget_bound p q).1
  unfold distanceFactor
  rw [div_mul_cancel₀ _ a.ne']
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith only [h]),?_⟩
  exact div_lt_self h (by linarith only [h])

theorem adjustment (t : General q) (p : α → Point) (h : 0 < δ) :
    General (adjusted p q δ) ∧
      (∀ i, dist (adjusted p q δ i) (p i) < δ) ∧
      ∀ i, q i = p i → adjusted p q δ i = p i := by
  obtain ⟨f,l,k⟩ := factor p q h
  obtain ⟨_,u,y⟩ := budget_bound p q
  refine ⟨generic_step t f (fun i => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (u i) f.le) l),?_,fun _ e => interpolate_fixed e⟩
  intro i
  rw [adjusted,interpolate,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos f]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (y i) f.le) k

#print axioms adjustment
end TriangleTree.Deform
