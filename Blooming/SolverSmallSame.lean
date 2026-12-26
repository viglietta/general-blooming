import SolverSmallRow

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Set LeanCanny.ETR
variable {k M N : ℕ} {c : Polar.Table} {P : (Fin k → ℝ) → Set (Fin 1 → ℝ)}

def line (x : ℝ) : Fin 1 → ℝ := fun _ => x

theorem same {X : Type} [TopologicalSpace X] {U V : Set X} (h : IsPreconnected U)
    (off : ∀ x ∈ U, x ∉ frontier V) {x y : X} (a : x ∈ U) (b : y ∈ U)
    (p : x ∈ V) : y ∈ V := by
  have inside {z} (hz : z ∈ U) (e : z ∈ V) : z ∈ interior V := by
    by_contra r
    exact off z hz ⟨subset_closure e,r⟩
  have out {z} (hz : z ∈ U) (e : z ∉ V) : z ∈ interior Vᶜ := by
    by_contra r
    exact off z hz (by rw [← frontier_compl V]; exact ⟨subset_closure e,r⟩)
  by_contra q
  have sub : U ⊆ interior V ∪ interior Vᶜ := by
    intro z hz
    by_cases k : z ∈ V
    · exact Or.inl (inside hz k)
    exact Or.inr (out hz k)
  obtain ⟨w,_,m,n⟩ := h _ _ isOpen_interior isOpen_interior sub
    ⟨x,a,inside a p⟩ ⟨y,b,out b q⟩
  exact (interior_subset n) (interior_subset m)

theorem reduces (M : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    Extremum.expand 1 M f (Formula.extend (line x)) = value M f x := by
  rw [BoxBoundary.expand_top 0 M f _ (fun _ => 0) x (by simp) (by simp [Formula.extend,line])]
  simp [Extremum.expand]

end TriangleTree.SmallTest
