import SolverSmallStable
import SolverSmallWriter

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open Set Topology Filter
variable {k : ℕ} {Q : (Fin k → ℝ) → ℝ → Prop}

theorem select (D : Scheme Q) {z : X → Fin k → ℝ}
    (h : ∀ j, Scalar s (fun x => z x j)) :
    ∃ r : X → ℝ, Scalar s r ∧ ∀ x, 0 < r x ∧ ∀ t ∈ Ioo 0 (r x),
      ((∀ᶠ u in 𝓝[>] (0:ℝ), Q (z x) u) ↔ Q (z x) t) := by
  obtain ⟨M,N,c,g⟩ := finite_table D
  exact ⟨_,write h M N c,fun x => ⟨positive ..,fun _ m => eventually_iff g _ m⟩⟩

theorem lower {z : X → Fin k → ℝ} (D : Scheme Q)
    (h : ∀ j, Scalar s (fun x => z x j))
    (good : ∀ x, ∀ᶠ u in 𝓝[>] (0:ℝ), ¬ Q (z x) u) :
    ∃ r : X → ℝ, Scalar s r ∧ ∀ x, 0 < r x ∧ ∀ t > 0, Q (z x) t → r x ≤ t := by
  obtain ⟨r,w,p⟩ := select D h
  refine ⟨r,w,fun x => ⟨(p x).1,fun t a b => ?_⟩⟩
  by_contra! e
  obtain ⟨y,u,v⟩ := ((good x).and (((p x).2 t ⟨a,e⟩).mpr b)).exists
  exact u v

#print axioms select
#print axioms lower
end TriangleTree.SmallTest
