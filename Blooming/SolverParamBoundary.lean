import SolverParamFrontier
import SolverParamGridSpace
import SolverParamMachine
import SolverParamSplitSpace
import SolverBoundarySyntax

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero.Boundary
open Emit (ones)

def width (k n d : ℕ) := extent (k+1) (n+1) (2*d) (2*d)
def height (n d : ℕ) := Polar.order (n+1) (2*d+1)

variable {X : Type} {s : X → Word} {k n d : X → ℕ} {f : X → Term}

theorem relation_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Space s (fun x => ones (d x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x) :
    let M := fun x => width (k x) (n x) (d x)
    let N := fun x => height (n x) (d x)
    Short s M ∧ Short s N ∧ ∃ q, Walk.Entries s q ∧ ∀ x,
      (∃ u < (M x+1)^(k x+1), ∃ b ≤ N x, q x u b ≠ 0) ∧
        Relation (k x) (n x) (d x) (M x) (N x) (f x) (q x) := by
  intro M N
  have hk' := hk.unaryAdd (Space.unaryConst s 1)
  have hn' := hn.unaryAdd (Space.unaryConst s 1)
  have hD := (Short.const s 2).mul (Short.ofUnary hd)
  have hN : Short s N := (Short.const s 2).mul (hD.succ.radixPow hn')
  have hM : Short s M := ((Short.const s 2).mul (Short.ofUnary hk')).mul (hN.mul hD)
  let rhs := fun x => Syntax.rhs (k x) (n x) (d x) (f x)
  have read : ReadRHS s rhs := by
    intro Y u x i ctx hi
    exact Syntax.rhs_space (hk.lift x ctx) (hn.lift x ctx) (hd.lift x ctx) (hf.lift x ctx) hi
  obtain ⟨p,e,c,A,hp,he,hc,hA,pos,deg,sol⟩ := grid hk' hn' hD read
    (fun x i _ => Syntax.rhs_extend_degree _ _ _ _ i (bound x) _)
  have hL := hD.succ.radixPow (hk'.unaryAdd hn')
  obtain ⟨q,hq,ok⟩ := construct hk' hn' hD hD hL (Short.ofUnary hn)
    (fun _ => Nat.lt_succ_self _) hA (fun x => (pos x).ne') hp he hc deg
  exact ⟨hM,hN,q,hq,fun x => ⟨(ok x).1,fun T z eq =>
    (ok x).2 T _ (sol x T z eq) (z (n x)) rfl⟩⟩

theorem boundary_space {F : ∀ x, (Fin (k x) → ℝ) → (Fin (n x) → ℝ) → ℝ}
    (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hd : Space s (fun x => ones (d x))) (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x)
    (ok : ∀ x p t z y, (f x).eval (Syntax.env p t z y) = F x p z)
    (cf : ∀ x, Continuous (fun w : (Fin (k x) → ℝ) × (Fin (n x) → ℝ) => F x w.1 w.2))
    (pos : ∀ x p z, 0 ≤ F x p z) :
    let M := fun x => width (k x) (n x) (d x)
    Short s M ∧ ∃ c, IntFamily s c ∧ ∀ x, (∃ u < (M x+1)^(k x), c x u ≠ 0) ∧
      Vanishes (k x) (M x) (c x) (feasible (F x)) := by
  intro M
  obtain ⟨hM,hN,q,hq,rel⟩ := relation_space hk hn hd hf bound
  obtain ⟨a,b,_,_,_,hc,lead⟩ := select_space hk hM hN hq (fun x => (rel x).1)
  exact ⟨hM,_,hc,fun x =>
    ⟨(lead x).nz,boundary (ok x) (cf x) (pos x) (rel x).2 (lead x)⟩⟩

#print axioms relation_space
#print axioms boundary_space
end Bridge.Workspace.Param
