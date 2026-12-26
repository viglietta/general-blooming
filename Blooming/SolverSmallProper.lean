import SolverSmallIndependent
import SolverFanUnits
import SolverSpineAngle

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Deform (Allowed Gap place)
variable {α : Type} [Fintype α] {p : α → Point} {K : Set (Set α)} {d : ℝ}
    {F : Set α} {u : α → ℝ}

open Book.Spine

theorem sq_eq_zero {x : Point} (h : Book.Spine.sq x = 0) : x = 0 := by
  have u : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 0 := by
    simpa only [Book.Spine.sq,ip,pow_two] using h
  ext <;> change _ = (0:ℝ) <;>
    nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]

theorem face_proper {i j k : α} (e : i ≠ j) (u : i ≠ k) (v : j ≠ k)
    (l : 0 < d) (g : Gap K p d) (h : F ∈ K) (a : i ∈ F) (b : j ∈ F) (c : k ∈ F) :
    0 < size ⟨p i,p j,p k⟩ := by
  let x := p j - p k
  let y := p i - p k
  change 0 < Book.Spine.sq (wedge x y)
  refine (sq_ge _).lt_of_ne ?_
  intro eq
  have z := sq_eq_zero eq.symm
  have m : Book.Spine.sq x • y - ip x y • x = 0 := by
    rw [← Blade.cross_back,z]
    ext <;> simp [wedge]
  have n := sq_eq_zero (independent e u l g h a b c m)
  have k' : (1:ℝ) • x - (0:ℝ) • y = 0 := by simp [n]
  exact one_ne_zero (independent e.symm v l g h b a c k')

#print axioms face_proper

end TriangleTree.SmallTest
