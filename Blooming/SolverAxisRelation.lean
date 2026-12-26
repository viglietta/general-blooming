import SolverAxisZero
namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n d : X → ℕ} {f : X → Term}

theorem axis_relation {i : ∀ x, Fin (n x)} (hi : Short s (fun x => (i x).val)) (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Space s (fun x => ones (d x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x) :
    let M := fun x => extent (k x+1) (n x) (2*d x) (2*d x)
    let N := fun x => Polar.order (n x) (2*d x+1)
    Short s M ∧ Short s N ∧ ∃ q, Walk.Entries s q ∧ ∀ x,
      (∃ u < (M x+1)^(k x+1), ∃ b ≤ N x, q x u b ≠ 0) ∧
        AxisLaw (k x) (n x) (d x) (M x) (N x) (f x) (i x) (q x) := by
  intro M N
  have hk' := hk.unaryAdd (Space.unaryConst s 1)
  have hD := (Short.const s 2).mul (Short.ofUnary hd)
  have hN : Short s N := (Short.const s 2).mul (hD.succ.radixPow hn)
  have hM : Short s M := ((Short.const s 2).mul (Short.ofUnary hk')).mul (hN.mul hD)
  let rhs := fun x => Syntax.rhs (k x) (n x) (d x) (f x)
  have read : ReadRHS s rhs := by
    intro Y u x i ctx hi
    exact Syntax.rhs_space (hk.lift x ctx) (hn.lift x ctx) (hd.lift x ctx) (hf.lift x ctx) hi
  obtain ⟨p,e,c,A,hp,he,hc,hA,pos,deg,sol⟩ := grid hk' hn hD read
    (fun x i _ => Syntax.rhs_extend_degree _ _ _ _ i (bound x) _)
  have hL := hD.succ.radixPow (hk'.unaryAdd hn)
  obtain ⟨q,hq,ok⟩ := construct hk' hn hD hD hL hi
    (fun x => (i x).isLt) hA (fun x => (pos x).ne') hp he hc deg
  exact ⟨hM,hN,q,hq,fun x => ⟨(ok x).1,fun T z eq =>
    (ok x).2 T _ (sol x T z eq) (z (i x).val) rfl⟩⟩

#print axioms axis_relation

end
end Bridge.Workspace.Param
