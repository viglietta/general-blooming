import SolverDeformCorrection

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {g : Point → Point} {s : Set Point}

theorem onto (small : LipschitzWith (1/2) g) :
    Function.Bijective (fun x => x+g x) := by
  have k (x y : Point) : dist (g x) (g y) ≤ (1/2:ℝ) * dist x y := by
    simpa using small.dist_le_mul x y
  constructor
  · intro x y h
    have u : dist x y = dist (g x) (g y) := by
      rw [dist_eq_norm,dist_comm,dist_eq_norm]
      change x + g x = y + g y at h
      rw [show x-y = g y-g x by rw [sub_eq_sub_iff_add_eq_add,add_comm (g y) y]; exact h]
    exact dist_le_zero.mp (by linarith only [u,k x y])
  intro y
  obtain ⟨z,p⟩ := correction (fun x => y-g x) (by
    intro x w
    rw [dist_sub_left]
    exact k x w)
  exact ⟨z,(sub_eq_iff_eq_add.mp p).symm⟩

theorem ambient (h : LipschitzOnWith (1/2) g s) :
    ∃ U : Point ≃ₜ Point, ∀ x ∈ s, U x = x+g x := by
  obtain ⟨f,small,agree⟩ := extend h
  let e := Equiv.ofBijective (fun x => x+f x) (onto small)
  have lower (x y : Point) : dist x y ≤ 2 * dist (e x) (e y) := by
    have b : dist (f x) (f y) ≤ (1/2:ℝ) * dist x y := by
      simpa using small.dist_le_mul x y
    have p := dist_triangle (x+f x) (y+f y) (y+f x)
    rw [dist_add_right,dist_add_left] at p
    change dist x y ≤ 2 * dist (x+f x) (y+f y)
    rw [dist_comm (f x) (f y)] at b
    linarith only [b,p]
  have back : LipschitzWith 2 e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using lower (e.symm x) (e.symm y)
  exact ⟨⟨e,continuous_id.add small.continuous,back.continuous⟩,fun x hx =>
    congrArg (x+·) (agree hx).symm⟩

#print axioms ambient
end TriangleTree.Deform
