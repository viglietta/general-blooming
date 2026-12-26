import SolverContactRadiusSyntax
import SolverContactRadiusExpansionAccess
import SolverTriangularTensorLaw

namespace Bridge.Workspace.Triangular.Tensor.Input
open Complexity LeanCanny.ETR Finset Rewrite
open FiniteDrawing.FiniteZero.Boundary.Syntax (env env_multiplier)
open Param.Interp (mult)
open Bridge.Emit (ones)
noncomputable section

theorem mon_param {k n : ℕ} (z : Fin k → ℝ) (y : Fin n → ℝ) (e : ℕ → ℕ) :
    Polar.mon (k+1) (env z 1 y 0) e = Polar.mon k (Formula.extend z) e := by
  rw [Polar.mon,prod_range_succ,env_multiplier,one_pow,mul_one]
  exact prod_congr rfl fun j hj => by simp [Formula.extend,env,mem_range.mp hj]

theorem recover {k n D : ℕ} {w : Coefs} (mom : Grid.Moments D w) (le : k ≤ n) (P h : Term)
    (deg : (syntaxTerm n k P h).toData.size ≤ D) (z : Fin k → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    let f := expansion k n D w (syntaxTerm n k P h)
    test n ((D+1)^(k+2+n)) f.e (f.Q (Menu.append z t)) (Formula.extend y) =
      (mult (k+2) n D w : ℝ) * LocalAxis.pinnedCost le P h z t y := by
  intro f
  have d := (SectionTerms.degree (k+2+n) (syntaxTerm n k P h)).raise deg
  have law := Param.Interp.recover (k:=k+2) (n:=n) mom (fun _ => syntaxTerm n k P h) 0 d
    (env (Menu.append z t) 1 y 0) (Formula.extend y)
  rw [Param.env_trunc,syntax_eval le] at law
  rw [law]
  refine sum_congr rfl fun l _ => ?_
  rw [mon_param]
  exact mul_assoc _ _ _

theorem pinned {X : Type} {s : X → Word} {k n : X → ℕ} {P h : X → Term}
    (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits))
    (le : ∀ x, k x ≤ n x) :
    ∃ D B R, Short s D ∧ Short s B ∧ Short s R ∧
      ∃ f : ∀ x, Input (k x) (n x) (D x) (B x) (R x),
        Read s f ∧ ∀ x, ∃ C : ℝ, C ≠ 0 ∧ ∀ z t (y : Fin (n x) → ℝ),
          test (n x) (R x) (f x).e ((f x).Q (Menu.append z t)) (Formula.extend y) =
            C * LocalAxis.pinnedCost (le x) (P x) (h x) z t y := by
  let F x := syntaxTerm (n x) (k x) (P x) (h x)
  let D x := (F x).toData.size
  have hf : Space s (fun x => (F x).toData.toBits) := syntax_space hn hk hp hh
  have hd : Short s D := (Short.wordLength hf).change fun _ => LeanCanny.Data.length_toBits _
  obtain ⟨w,hw,mom⟩ := Grid.family hd
  refine ⟨D,fun x => (k x+1)*D x,fun x => (D x+1)^(k x+2+n x),
    hd,(Short.ofUnary hk.unarySucc).mul hd,hd.succ.radixPow (hk.unarySucc.unarySucc.unaryAdd hn),
    fun x => expansion (k x) (n x) (D x) (w x) (F x),
    expansion_read (f:=F) (w:=w) hn hk hd hw hf,?_⟩
  intro x
  refine ⟨(mult (k x+2) (n x) (D x) (w x) : ℝ),?_,
    recover (mom x) (le x) (P x) (h x) le_rfl⟩
  rw [mult,Int.cast_pow]
  exact pow_ne_zero _ (Grid.scale_real_pos (mom x)).ne'

#print axioms pinned
end
end Bridge.Workspace.Triangular.Tensor.Input
