import SolverSmallOrder
import SolverSmallFinite
import SolverDeformMass

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open TriangleTree.Deform (place total)
variable {ι J : Type} [Fintype J]

abbrev Axis := Option Bool

def coord (x : Point) : Axis → ℝ
  | none => x.1
  | some false => x.2.1
  | some true => x.2.2

theorem coord_place (p : J → Point) (u : J → ℝ) (a : Axis) :
    coord (place p u) a = ∑ j, u j * coord (p j) a := by
  unfold place
  generalize (univ : Finset J) = l
  induction l using Finset.induction_on with
  | empty => rcases a with _|(_|_) <;> simp [coord]
  | @insert j l hj ih =>
    rw [sum_insert hj,sum_insert hj,← ih]
    rcases a with _|(_|_) <;> rfl

theorem coord_dist (x y : Point) (t : ℝ) : dist x y < t ↔
    ∀ a, coord x a - coord y a < t ∧ coord y a - coord x a < t := by
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ i
    rcases i with _|(_|_) <;> simp only [coord] <;> constructor <;> linarith
  intro h
  have x₁ := h none
  have x₂ := h (some false)
  have x₃ := h (some true)
  simp only [coord] at x₁ x₂ x₃
  exact ⟨⟨by linarith,x₁.1⟩,⟨by linarith,x₂.1⟩,by linarith,x₃.1⟩

def VectorPoly (p : (ι → ℝ) → Point) := ∀ a, Poly (fun z => coord (p z) a)

theorem weighted {u : (ι → ℝ) → J → ℝ} {p : (ι → ℝ) → J → Point}
    (m : ∀ j, Poly (fun z => u z j)) (v : ∀ j, VectorPoly (fun z => p z j)) :
    VectorPoly (fun z => place (p z) (u z)) := by
  intro a
  simp only [coord_place]
  exact Poly.sum (F:=fun j z => u z j * coord (p z j) a)
    (fun j => (m j).mul (v j a)) univ

theorem distance {x y : (ι → ℝ) → Point} {t : (ι → ℝ) → ℝ}
    (a : VectorPoly x) (b : VectorPoly y) (c : Poly t) :
    Test (fun z => dist (x z) (y z) < t z) := by
  simp only [coord_dist]
  apply Test.all_of
  intro i
  exact (Test.lt ((a i).sub (b i)) c).both (Test.lt ((b i).sub (a i)) c)

#print axioms weighted
#print axioms distance

end TriangleTree.SmallTest
