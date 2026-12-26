import SolverSampleShellAngle

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Filter Set Topology

namespace Polygon
variable {n : ℕ} (A : Polygon n)

structure Fits (μ : ℝ) : Prop where
  small : μ ∈ Ioo (0:ℝ) (1/100)
  angle : ∀ i, μ ≤ |(A.normal (i-1) 0).det (A.normal i 0)|
  gap : ∀ i j, j ≠ i → j ≠ i+1 → μ ≤ (A.normal i 0).slack (A.p j).1 (A.p j).2 0

theorem fits : ∀ᶠ μ : ℝ in 𝓝 0, 0 < μ → A.Fits μ := by
  have h : ∀ᶠ μ : ℝ in 𝓝 0, μ < 1/100 := gt_mem_nhds (by norm_num)
  have e : ∀ᶠ μ : ℝ in 𝓝 0, ∀ i, μ ≤ |(A.normal (i-1) 0).det (A.normal i 0)| :=
    eventually_all.mpr fun i => (show ∀ᶠ μ : ℝ in 𝓝 0,
      μ < |(A.normal (i-1) 0).det (A.normal i 0)| from gt_mem_nhds
        (A.angle_pos i 0 0)).mono fun _ l => l.le
  have g : ∀ᶠ μ : ℝ in 𝓝 0, ∀ i j, j ≠ i → j ≠ i+1 →
      μ ≤ (A.normal i 0).slack (A.p j).1 (A.p j).2 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases r : j ≠ i ∧ j ≠ i+1
    · exact (show ∀ᶠ μ : ℝ in 𝓝 0, μ < (A.normal i 0).slack (A.p j).1 (A.p j).2 0
        from gt_mem_nhds (A.strict_slack i j 0 r.1 r.2)).mono fun _ l _ _ => l.le

    exact Eventually.of_forall fun _ p q => (r ⟨p,q⟩).elim
  exact (h.and (e.and g)).mono fun _ u p => ⟨⟨p,u.1⟩,u.2.1,u.2.2⟩

def sides (s : Fin (n+1) → ℝ) (i : Fin (n+1)) := A.normal i (s i)

variable {A} (f : A.Fits μ) (s : Fin (n+1) → ℝ)
include f

theorem Fits.at_vertex (i : Fin (n+1)) :
    μ ≤ |(A.sides s (i-1)).det (A.sides s i)| := f.angle i

theorem Fits.outward (i : Fin (n+1)) : μ ≤ |(A.sides s i).det (A.sides s (i+1))| := by
  simpa only [add_sub_cancel_right] using f.at_vertex s (i+1)

theorem Fits.inward (i : Fin (n+1)) : μ ≤ |(A.sides s i).det (A.sides s (i-1))| := by
  have e (I H : Side) : I.det H = -(H.det I) := by unfold Side.det; ring
  rw [e,abs_neg]
  exact f.at_vertex s i

theorem Fits.spare (i j : Fin (n+1)) (h : j ≠ i) (e : j ≠ i+1) :
    μ ≤ (A.sides s i).slack (A.p j).1 (A.p j).2 0 := by
  have z := f.gap i j h e
  simpa only [sides,Side.slack,normal,zero_mul] using z

#print axioms fits
#print axioms Fits.spare
end Polygon
end TriangleTree.Book.Jacket
