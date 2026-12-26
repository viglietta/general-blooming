import SolverTriangularProject
import SolverTriangularRegular
import SolverTriangularRealize
import SolverTriangularLayout
import SolverSectionCuts

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open BoxSyntax (params vars params_space vars_space cost_nonneg)
open BoxBoundary (region familyRegion)
open SectionTerms (onVector)
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n : X → ℕ} {P t : X → Term}

theorem ordinary (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ M N c, Short s M ∧ Short s N ∧ Walk.Entries s c ∧ ∀ x,
      Projected (n x+2) (k x) (M x) (N x) (c x)
        (fun z => region (domain (n x) (P x) z) (onVector (n x) (t x))) := by
  obtain ⟨M,N,c,hM,hN,hc,h⟩ := project (a:=fun x => n x+2) (k:=k)
    (params_space hn hk) (vars_space hn (Space.unaryConst s 0)) (plain_space hn hk hp ht)
    (fun _ => rfl) (fun x => (plain_spec (n x) (k x) (P x) (t x)).encode)
    (fun _ => cost_nonneg _ _ _ _ _)
  refine ⟨M,N,c,hM,hN,hc,fun x z => ?_⟩
  dsimp only
  rw [← plain_region]
  exact h x z

theorem paired (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ M N c, Short s M ∧ Short s N ∧ Walk.Entries s c ∧ ∀ x,
      Projected (n x+n x+3) (k x) (M x) (N x) (c x) (fun z =>
        familyRegion (pairSet (domain (n x) (P x) z) (onVector (n x) (t x))) (pairedCost (n x))) := by
  have two := hn.unaryAdd hn
  obtain ⟨M,N,c,hM,hN,hc,h⟩ := project (a:=fun x => n x+n x+3) (k:=k)
    (params_space two ((Space.unaryConst s 1).unaryAdd hk)) (vars_space two (Space.unaryConst s 0))
    (double_space hn hk hp ht) (by intro x; unfold params; omega)
    (fun x => (double_spec (n x) (k x) (P x) (t x)).encode) (fun _ => cost_nonneg _ _ _ _ _)
  refine ⟨M,N,c,hM,hN,hc,fun x z => ?_⟩
  dsimp only
  rw [← double_region]
  exact h x z

theorem effective (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    ∃ L A p M B c, Short s L ∧ Short s A ∧ Walk.Entries s p ∧
      Short s M ∧ Short s B ∧ Walk.Entries s c ∧ ∀ x (z : Fin (k x) → ℝ),
      IsCompact (domain (n x) (P x) z) → ∀ I : Set ℝ, IsOpen I →
      (∀ v ∈ I, ¬ Cut (n x+1) (L x) (A x) (p x) z v ∧
        ¬ Cut (n x+n x+2) (M x) (B x) (c x) z v) →
        Regular (domain (n x) (P x) z) (onVector (n x) (t x)) I := by
  obtain ⟨L,A,p,hL,hA,pr,a⟩ := ordinary hn hk hp ht
  obtain ⟨M,B,c,hM,hB,cr,b⟩ := paired hn hk hp ht
  exact ⟨L,A,p,M,B,c,hL,hA,pr,hM,hB,cr,fun x z comp _ op clear =>
    regular_projected (F:=run (k:=k x) (n x) (P x)) (a x) (b x) z (run_degree _ _ z) comp
      (SectionTerms.degree (n x) (t x)).continuous.continuousOn op clear⟩

#print axioms effective
end
end Bridge.Workspace.Triangular.BoxCut
