import SolverContactRadiusPinned
import SolverTriangularLayout
import SolverTriangularAppend

namespace Bridge.Workspace.Triangular.Tensor.Input
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero
open Boundary.Syntax (env env_low total_eval)
open BoxSyntax (square minus square_eval minus_eval square_space minus_space)
open SectionTerms (applyAt placed applyAt_space)
open BoxCut (place place_eval pinned pin_eval)
open Bridge.Emit (ones)
noncomputable section

def syntaxTerm (n k : ℕ) (P h : Term) :=
  (place n k (k+1) 0 0 (pinned n P k)).add
    (square (minus (applyAt n (k+1) 0 h) (.var k)))

theorem syntax_eval {n k : ℕ} (le : k ≤ n) (P h : Term)
    (z : Fin k → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    (syntaxTerm n k P h).eval (env (Menu.append z t) 1 y 0) =
      LocalAxis.pinnedCost le P h z t y := by
  have low : BoxCut.tail 0 k (Menu.append z t) = z := by
    funext i
    have lt : i.val < k+1 := i.isLt.trans (Nat.lt_succ_self _)
    simp [BoxCut.tail,Formula.extend,lt,Menu.append]
  have next : Menu.append z t ⟨k,Nat.lt_succ_self _⟩ = t := by simp [Menu.append]
  have fit : 0+n ≤ n := by omega
  have eq : ∀ i : Fin n, y ⟨0+i.val,by omega⟩ = y i := by intro i; simp
  rw [syntaxTerm,Term.eval,square_eval,minus_eval,
    place_eval (k:=k) (a:=0) (offset:=0) (Menu.append z t) 1 y 0 (pinned n P k) y (by omega) fit eq,
    placed (offset:=0) (Menu.append z t) 1 y 0 h y fit eq,Term.eval,env_low (Menu.append z t) 1 y 0
      ⟨k,Nat.lt_succ_self _⟩,next,low,BoxCut.run,pinned,Term.eval,square_eval,
    BoxCut.clean_eval,total_eval,← Fin.sum_univ_eq_sum_range]
  simp only [pin_eval le z y,BoxCut.projectTo,LocalAxis.pinnedCost,Param.sliceCost]
  exact add_right_comm _ _ _

theorem syntax_space {X : Type} {s : X → Word} {k n : X → ℕ} {P h : X → Term}
    (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => (syntaxTerm (n x) (k x) (P x) (h x)).toData.toBits) := by
  have zero := Space.unaryConst s 0
  exact (BoxCut.place_space hn hk hk.unarySucc zero zero (BoxCut.pinned_space hn hp hk)).addTerm
    (square_space (minus_space (applyAt_space hn hk.unarySucc zero hh) hk.variableTerm))

#print axioms syntax_eval
#print axioms syntax_space
end
end Bridge.Workspace.Triangular.Tensor.Input
