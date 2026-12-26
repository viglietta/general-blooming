import SolverTopRow
import SolverFlatRelation
import SolverDependence
import SolverRationalTest

namespace Bridge.Workspace.Walk
open Complexity Finset

variable {X : Type} {s : X → Word} {M N rows : X → ℕ} {A : X → ℕ → ℕ → ℤ}
    {ι : X → Type} {R : ∀ x, Set (ℝ × (ι x → ℝ))}

def Represents (A : ℕ → ℕ → ℤ) (rows M N : ℕ)
    {I : Type} (R : Set (ℝ × (I → ℝ))) (i : I) : Prop :=
  ∀ p ∈ R, ∃ g : ℕ → ℝ, ∀ a : Fin (M+1), ∀ b : Fin (N+1),
    (p.1⁻¹)^a.val * (p.2 i)^b.val =
      ∑ j ∈ range rows, (A j (a.val*(N+1)+b.val) : ℝ) * g j

def Eliminates (f : ℕ → ℤ) (N : ℕ) {I : Type} (R : Set (ℝ × (I → ℝ))) (i : I) : Prop :=
  (∃ b : Fin (N+1), f b.val ≠ 0) ∧
  ∀ z, ((0:ℝ),z) ∈ closure R → (∑ b : Fin (N+1), (f b.val : ℝ) * (z i)^b.val) = 0

theorem Entries.eliminate (h : Entries s A) (hr : Short s rows)
    (hM : Short s M) (hN : Short s N)
    (lt : ∀ x, rows x < (M x + 1)*(N x + 1))
    (pos : ∀ x, ∀ p ∈ R x, 0 < p.1) (i : ∀ x, ι x)
    (rep : ∀ x, Represents (A x) (rows x) (M x) (N x) (R x) (i x)) :
    ∃ f, IntFamily s f ∧ ∀ x, Eliminates (f x) (N x) (R x) (i x) := by
  obtain ⟨c,hc,e⟩ := h.dependence hr (hM.succ.mul hN.succ) lt
  refine ⟨fun x b => c x (topRow (c x) (M x) (N x)*(N x+1)+b),hc.top_row hM hN,fun x => ?_⟩
  refine top_spec (pos x) (i x) (c x) (flat_ne (M x) (N x) _ (e x).1) ?_
  intro p hp
  obtain ⟨g,hg⟩ := rep x p hp
  exact flat_relation (M x) (N x) (rows x) (c x) (A x) g
    (fun a b => (p.1⁻¹)^a.val * (p.2 (i x))^b.val) (e x).2 hg

#print axioms Entries.eliminate
end Bridge.Workspace.Walk
