import SolverTriangularPinned
import SolverTriangularScope

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero.Sweep
open SectionTerms (locus onVector)
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}
    {extra : ∀ x, Menu.Book (n x)}

theorem axis_pages (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    ∃ m : ∀ x, Menu.Book (n x), Menu.Pages s m ∧
      ∀ x, IsCompact (locus (n x) (P x)) → ∀ i : Fin (n x), ∀ z : Fin i.val → ℝ,
        ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, ¬ (m x i).Root z t) →
          Regular (face (locus (n x) (P x)) i.isLt.le z) (fun v => v i) I := by
  have both : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  have dim := hn.lift Sigma.fst both.fstField
  have base := pinned_space dim (hp.lift Sigma.fst both.fstField) both.sndField
  obtain ⟨m,read,reg⟩ := pages (k:=n) (s:=s)
    (n:=fun a => n a.1) (P:=fun a => pinned (n a.1) (P a.1) a.2.val)
    (t:=fun a => .var a.2.val) dim base both.sndField.variableTerm
  refine ⟨m,read,fun x comp i z I op clear => ?_⟩
  have h := reg ⟨x,i⟩ z
  dsimp only at h
  rw [pinned_domain (P x) i.isLt.le z,coordinate i] at h
  exact h (compact_face comp _ _) I op clear

theorem coordinate_sweep (hn : Space s (fun x => ones (n x))) (pos : ∀ x, 0 < n x)
    (hp : Space s (fun x => (P x).toData.toBits)) (he : Menu.Pages s extra) :
    ∃ m : ∀ x, Menu.Book (n x), ∃ p D, Menu.Pages s m ∧ RootList s p D ∧
      (∀ x i z v, (extra x i).Root z v → (m x i).Root z v) ∧
      (∀ x z (i : Fin (n x)), Menu.Prefix (m x) z i.val →
        ∀ v, (m x i).Root (prev i.val z) v → (p x).eval v = 0) ∧
      ∀ x, IsCompact (locus (n x) (P x)) → ∀ i : Fin (n x), ∀ z : Fin i.val → ℝ,
        ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, ¬ (m x i).Root z t) →
          Regular (face (locus (n x) (P x)) i.isLt.le z) (fun v => v i) I := by
  obtain ⟨m,fast,reg⟩ := axis_pages hn hp
  let M (x : X) : Menu.Book (n x) := fun i => (m x i).union (extra x i)
  have read : Menu.Pages s M := Menu.Read.union fast he
  obtain ⟨q,D,hq,cover⟩ := Menu.cover hn pos read
  exact ⟨M,q,D,read,hq,fun _ _ _ _ h => Menu.root_union.mpr (.inr h),cover,
    fun x comp i z I op clear => reg x comp i z I op (fun v hv yes =>
      clear v hv (Menu.root_union.mpr (.inl yes)))⟩

#print axioms axis_pages
#print axioms coordinate_sweep
end
end Bridge.Workspace.Triangular.BoxCut
