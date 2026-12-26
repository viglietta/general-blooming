import SolverDeformCompact
import SolverDeformGap

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

variable {X : Type} [TopologicalSpace X] {P : X → α → Point} {A : Set X}

theorem uniform (h : IsCompact A) (c : ∀ i, Continuous (fun x => P x i))
    (safe : ∀ x ∈ A, ∀ u v, Allowed K u → Allowed K v → Apart u v →
      total u = 1 → total v = 1 → place (P x) u ≠ place (P x) v) :
    ∃ d > 0, ∀ x ∈ A, Gap K (P x) d := by
  let F (z : X × (α → ℝ) × (α → ℝ)) :=
    dist (place (P z.1) z.2.1) (place (P z.1) z.2.2)
  have l : Continuous F := by
    refine Continuous.dist ?_ ?_
    · exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp
        (continuous_fst.comp continuous_snd)).smul ((c i).comp continuous_fst))
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd)).smul ((c i).comp continuous_fst))
  by_cases ne : (A ×ˢ tests K).Nonempty
  · obtain ⟨⟨x,u,v⟩,⟨hx,⟨⟨a,f⟩,b,g⟩,w⟩,m⟩ :=
      (h.prod (compact_tests K)).exists_isMinOn ne l.continuousOn
    refine ⟨F (x,u,v),dist_pos.mpr (safe x hx u v a b w f g),?_⟩
    intro y hy j k r s t o p
    have hy' : (y,j,k) ∈ A ×ˢ tests K := ⟨hy,⟨⟨r,o⟩,s,p⟩,t⟩
    have le : F (x,u,v) ≤ F (y,j,k) := m hy'
    exact le
  exact ⟨1,one_pos,fun x hx u v a b w f g =>
    (ne ⟨(x,u,v),hx,⟨⟨a,f⟩,b,g⟩,w⟩).elim⟩

theorem exists_gap (safe : ∀ u v, Allowed K u → Allowed K v → Apart u v →
    total u = 1 → total v = 1 → place p u ≠ place p v) :
    ∃ d > 0, Gap K p d := by
  obtain ⟨d,h,k⟩ := uniform (P:=fun _ : ℝ => p) (K:=K)
    (isCompact_singleton (x:=(0:ℝ))) (fun _ => continuous_const) (fun _ _ => safe)
  exact ⟨d,h,k 0 rfl⟩

#print axioms uniform
#print axioms exists_gap
end TriangleTree.Deform
