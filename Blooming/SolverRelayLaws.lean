import SolverContactRadiusBranches
import SolverTriangularAxisCover
import SolverTriangularMenu

namespace Bridge.Workspace.Relay
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Set
open Triangular
open Emit (ones)
noncomputable section

def JetLaws : Prop :=
  ∀ {X : Type} {s : X → Word} {n k M N : X → ℕ}
    {c : ∀ x, Fin (n x) → Polar.Table},
    Space s (fun x => ones (n x)) → Space s (fun x => ones (k x)) →
    Short s M → Short s N → Param.AxisAccess s c →
    ∃ m : ∀ x, Menu (k x), Menu.Read s m ∧
      ∀ x (z : Fin (k x) → ℝ),
        let g := fun i => LocalAxis.axis (M x) (N x) (c x i) z
        (∀ i, LocalAxis.Live (M x) (N x) (g i)) →
        ∀ I : Set ℝ, IsOpen I → (∀ v ∈ I, ¬(m x).Root z v) →
          LocalAxis.Stable (M x) (N x) g I

def JointLaws : Prop :=
  ∀ {X : Type} {s : X → Word} {n k M N : X → ℕ} {P h : X → Term}
    {c : ∀ x, Fin (n x) → Polar.Table} (le : ∀ x, k x ≤ n x),
    Space s (fun x => ones (n x)) → Space s (fun x => ones (k x)) →
    Space s (fun x => (P x).toData.toBits) → Space s (fun x => (h x).toData.toBits) →
    Short s M → Short s N → Param.AxisAccess s c →
    ∃ m : ∀ x, Menu (k x), Menu.Read s m ∧
      ∀ x (z : Fin (k x) → ℝ),
        let g := fun i => LocalAxis.axis (M x) (N x) (c x i) z
        (∀ i, LocalAxis.Live (M x) (N x) (g i)) →
        ∀ I : Set ℝ, IsOpen I → (∀ v ∈ I, ¬(m x).Root z v) →
          LocalAxis.Joint (le x) (P x) (h x) z (M x) (N x) g I

end
end Bridge.Workspace.Relay
