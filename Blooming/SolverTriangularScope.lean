import SolverTriangularSteps
import SolverTriangularPrefix

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero.Sweep
open SectionTerms (onVector)
open Bridge.Emit (ones)
noncomputable section

abbrev Site {X : Type} (k : X → ℕ) := (x : X) × Fin (k x)

variable {X : Type} {s : X → Word} {k : X → ℕ}
    {n : Site k → ℕ} {P t : Site k → Term} {extra : ∀ x, Menu.Book (k x)}

theorem pages (hn : Space (Polar.request s k) (fun a => ones (n a)))
    (hp : Space (Polar.request s k) (fun a => (P a).toData.toBits))
    (ht : Space (Polar.request s k) (fun a => (t a).toData.toBits)) :
    ∃ m : ∀ x, Menu.Book (k x), Menu.Pages s m ∧
      ∀ a : Site k, ∀ z : Fin a.2.val → ℝ, IsCompact (domain (n a) (P a) z) →
      ∀ I : Set ℝ, IsOpen I → (∀ v ∈ I, ¬ (m a.1 a.2).Root z v) →
        Regular (domain (n a) (P a) z) (onVector (n a) (t a)) I := by
  have both : Space (Polar.request s k) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  obtain ⟨m,fast,reg⟩ := steps hn both.sndField hp ht
  exact ⟨fun x i => m ⟨x,i⟩,fast,reg⟩

theorem recursive (hk : Space s (fun x => ones (k x))) (pos : ∀ x, 0 < k x)
    (hn : Space (Polar.request s k) (fun a => ones (n a)))
    (hp : Space (Polar.request s k) (fun a => (P a).toData.toBits))
    (ht : Space (Polar.request s k) (fun a => (t a).toData.toBits))
    (he : Menu.Pages s extra) :
    ∃ m : ∀ x, Menu.Book (k x), ∃ p D, Menu.Pages s m ∧ RootList s p D ∧
      (∀ x i z v, (extra x i).Root z v → (m x i).Root z v) ∧
      (∀ x z (i : Fin (k x)), Menu.Prefix (m x) z i.val →
        ∀ v, (m x i).Root (prev i.val z) v → (p x).eval v = 0) ∧
      ∀ a : Site k, ∀ z : Fin a.2.val → ℝ, IsCompact (domain (n a) (P a) z) →
      ∀ I : Set ℝ, IsOpen I → (∀ v ∈ I, ¬ (m a.1 a.2).Root z v) →
        Regular (domain (n a) (P a) z) (onVector (n a) (t a)) I := by
  obtain ⟨m,fast,reg⟩ := pages hn hp ht
  let M (x : X) : Menu.Book (k x) := fun i => (m x i).union (extra x i)
  have read : Menu.Pages s M := Menu.Read.union fast he
  obtain ⟨q,D,hq,cover⟩ := Menu.cover hk pos read
  exact ⟨M,q,D,read,hq,fun _ _ _ _ h => Menu.root_union.mpr (.inr h),cover,
    fun a z comp I op clear => reg a z comp I op (fun v hv yes =>
      clear v hv (Menu.root_union.mpr (.inl yes)))⟩

#print axioms recursive
end
end Bridge.Workspace.Triangular.BoxCut
