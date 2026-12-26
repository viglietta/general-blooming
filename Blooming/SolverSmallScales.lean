import SolverSmallUniform

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

variable {J : Type} {P : J → X → ℝ → Prop}

theorem finiteScales (L : Finset J)
    (small : ∀ i x a b, 0 < a → a ≤ b → P i x b → P i x a)
    (selectEach : ∀ i, ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧ P i x (t x)) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ i ∈ L, P i x (t x) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨_,Scalar.one s,by simp⟩
  | @insert i l f ih =>
    obtain ⟨u,v,w⟩ := ih
    obtain ⟨t,r,e⟩ := selectEach i
    let m := fun x => 1/(1/t x + 1/u x)
    refine ⟨m,(Scalar.one s).div (((Scalar.one s).div r).add ((Scalar.one s).div v)),?_⟩
    intro x
    have a := one_div_pos.mpr (w x).1
    have b := one_div_pos.mpr (e x).1
    have p : 0 < m x := one_div_pos.mpr (add_pos b a)
    refine ⟨p,fun j h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl|g
    · have c := one_div_lt_one_div_of_lt b (lt_add_of_pos_right _ a)
      rw [one_div_one_div] at c
      exact small _ x _ _ p c.le (e x).2
    have c := one_div_lt_one_div_of_lt a (lt_add_of_pos_left _ b)
    rw [one_div_one_div] at c
    exact small _ x _ _ p c.le ((w x).2 j g)

#print axioms finiteScales

end TriangleTree.SmallTest
