import SolverAxisSingle

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n d : X → ℕ} {f : X → Term}
    {F : ∀ x, ℝ → (Fin (n x) → ℝ) → ℝ}

def AxisAccess (s : X → Word) (g : ∀ x, Fin (n x) → Polar.Table) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y))),
    Space u (fun y => s (x y)) → Short u (fun y => (i y).val) →
    Walk.Entries u (fun y => g (x y) (i y))

theorem axes (hn : Space s (fun x => ones (n x))) (hd : Space s (fun x => ones (d x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x)
    (ok : ∀ x (p : Fin 1 → ℝ) t z y, (f x).eval (Syntax.env p t z y) = F x (p 0) z) :
    let M := fun x => paramBound (n x) (d x)
    let N := fun x => coordBound (n x) (d x)
    Short s M ∧ Short s N ∧ ∃ g : ∀ x, Fin (n x) → Polar.Table, AxisAccess s g ∧
      (∀ x i, BivarNZ (M x) (N x) (g x i)) ∧
      ∀ x t z, ((0 : ℝ),z) ∈ closure (stationary (d x) (F x t)) →
        ∀ i, Bivariate (M x) (N x) (g x i) t (z i) = 0 := by
  intro M N
  have hD := (Short.const s 2).mul (Short.ofUnary hd)
  have hN : Short s N := (Short.const s 2).mul (hD.succ.radixPow hn)
  have hM : Short s M := (Short.const s (2*2)).mul (hN.mul hD)
  have h : Space (Polar.request s n) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  obtain ⟨g,hg,e⟩ := single (i:=fun a : (x : X) × Fin (n x) => a.2)
    (F:=fun a => F a.1) (Short.ofUnary h.sndField)
    (hn.lift Sigma.fst h.fstField) (hd.lift Sigma.fst h.fstField)
    (hf.lift Sigma.fst h.fstField) (fun a => bound a.1) (fun a => ok a.1)
  refine ⟨hM,hN,fun x i => g ⟨x,i⟩,?_,fun x i => (e ⟨x,i⟩).1,
    fun x t z hz i => (e ⟨x,i⟩).2 t z hz⟩
  intro Y u x i ctx hi Z v y a b ctx' ha hb
  have r := Space.onesOfShort hi (hn.lift x ctx) (fun w => (i w).isLt.le)
  exact hg (fun w => ⟨x (y w),i (y w)⟩) ((ctx.pair r).lift y ctx') ha hb

#print axioms axes

end
end Bridge.Workspace.Param
