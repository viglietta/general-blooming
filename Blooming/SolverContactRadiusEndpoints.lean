import SolverVectorRead
import SolverPortExact

namespace Bridge.Workspace.VectorRead
open Complexity FiniteDrawing.FiniteZero Thom Finset
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {z w : ∀ x, Fin (n x) → ℝ}

theorem carrier (read : VectorRead s z) (hn : Space s (fun x => ones (n x))) :
    ∃ p D, RootList s p D ∧ ∀ x i, (p x).eval (z x i) = 0 := by
  have h : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  obtain ⟨A⟩ := read Sigma.fst (fun a => a.2) h.fstField (Short.ofUnary h.sndField)
  obtain ⟨D,hd,le⟩ := uniform hn A.degree
  let P (x : X) (i : Fin (n x)) := A.p ⟨x,i⟩
  have polys : Companion.Family (k:=n) s P := by
    apply Companion.Family.ofFin (k:=n) (Short.ofUnary hn)
    intro Y t x i ctx hi
    have bit := Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)
    exact A.coeff.lift (fun y => ⟨x y,i y⟩) (ctx.pair bit)
  let F (x : X) := Companion.extend (P x)
  have fam : PolyFamily s F := polys
  refine ⟨_,_,⟨fam.prod (Short.ofUnary hn),(Short.ofUnary hn).mul hd,?_,?_⟩,?_⟩
  · intro x
    apply prod_induction _ (fun p => p ≠ (0 : Poly)) (fun _ _ => product_ne) one_ne_zero
    intro i hi
    have lt := mem_range.mp hi
    simpa [F,Companion.extend,P,lt] using A.nz ⟨x,⟨i,lt⟩⟩
  · intro x
    apply prod_degree (F x)
    intro i hi
    simpa [F,Companion.extend,P,hi] using (A.bound ⟨x,⟨i,hi⟩⟩).trans (le x ⟨i,hi⟩)
  · intro x i
    rw [Polynomial.eval_prod]
    apply prod_eq_zero (mem_range.mpr i.isLt)
    simpa [F,Companion.extend,P] using A.zero ⟨x,i⟩

theorem pair_carrier (a : VectorRead s z) (b : VectorRead s w)
    (hn : Space s (fun x => ones (n x))) :
    ∃ p D, RootList s p D ∧ ∀ x i,
      (p x).eval (z x i) = 0 ∧ (p x).eval (w x i) = 0 := by
  obtain ⟨p,_,hp,l⟩ := a.carrier hn
  obtain ⟨q,_,hq,r⟩ := b.carrier hn
  exact ⟨_,_,PortChoice.product hp hq,fun x i => by
    simp [Polynomial.eval_mul,l x i,r x i]⟩

#print axioms pair_carrier
end
end Bridge.Workspace.VectorRead
