import SolverSpecializeLevel
import SolverAxisInterval

namespace Bridge.Workspace.Specialize
open Complexity FiniteDrawing.FiniteZero Thom Param
open Emit (ones)
open JetFamily (atLevel)
noncomputable section

variable {X : Type} {s : X → Word} {n D M N : X → ℕ}
    {r : X → Poly} {g : ∀ x, Fin (n x) → Polar.Table}

theorem bound_space (hD : Short s D) (hM : Short s M) (hN : Short s N) :
    Short s (fun x => bound (D x) (M x) (N x)) := by
  have J := (Short.const s 2).mul (hD.add hM)
  have H := (Short.const s 1).mul (Short.const s 0)
  have B := ScaleAxes.bound_space J (Short.const s 0) H
  have E := ScaledTest.bound_space J hN H
  have K := (Short.const s 2).mul (J.succ.radixPow (Space.unaryConst s (1+1)))
  exact ((Short.const s (2*1)).mul (K.mul (B.add E))).add H

theorem axes (hn : Space s (fun x => ones (n x)))
    (hD : Short s D) (hM : Short s M) (hN : Short s N)
    (hr : PolyAccess s r) (nz : ∀ x, r x ≠ 0) (dp : ∀ x, natDegree (r x) ≤ D x)
    (hg : AxisAccess s g) :
    ∃ P : ∀ x, Fin (n x) → Poly, Companion.Family s P ∧
      (∀ x i, P x i ≠ 0) ∧ (∀ x i, natDegree (P x i) ≤ bound (D x) (M x) (N x)) ∧
      ∀ x t, (r x).eval t = 0 → ∀ i y, (∃ b ≤ N x, atLevel (M x) (g x i) t b ≠ 0) →
        Bivariate (M x) (N x) (g x i) t y = 0 → (P x i).eval y = 0 := by
  have h : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  obtain ⟨_,p,hp,ok⟩ := effective (g:=fun a : (x : X) × Fin (n x) => g a.1 a.2)
    (hD.lift Sigma.fst h.fstField) (hM.lift Sigma.fst h.fstField)
    (hN.lift Sigma.fst h.fstField) (hr.lift Sigma.fst h.fstField)
    (fun a => nz a.1) (fun a => dp a.1)
    (hg Sigma.fst (fun a => a.2) h.fstField (Short.ofUnary h.sndField))
  refine ⟨fun x i => p ⟨x,i⟩,Companion.Family.ofFin (P:=fun x i => p ⟨x,i⟩) (Short.ofUnary hn) ?_,
    fun x i => (ok ⟨x,i⟩).1,fun x i => (ok ⟨x,i⟩).2.1,?_⟩
  · intro Y u x i ctx hi
    have a := Space.onesOfShort hi (hn.lift x ctx) (fun y => (i y).isLt.le)
    exact hp.lift (fun y => ⟨x y,i y⟩) (ctx.pair a)
  · exact fun x t rt i y => (ok ⟨x,i⟩).2.2 t y rt

#print axioms axes
end
end Bridge.Workspace.Specialize
