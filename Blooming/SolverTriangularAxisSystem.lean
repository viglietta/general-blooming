import SolverTriangularAxisTop

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n d : X → ℕ} {f : X → Term}
    {F : ∀ x, (Fin (1+k x) → ℝ) → (Fin (n x) → ℝ) → ℝ}

theorem axes (hk : Space s (fun x => ones (k x))) (hn : Space s (fun x => ones (n x)))
    (hd : Space s (fun x => ones (d x))) (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x)
    (ok : ∀ x p t z y, (f x).eval (Syntax.env p t z y) = F x p z) :
    ∃ M N, Short s M ∧ Short s N ∧ ∃ q : ∀ x, Fin (n x) → Polar.Table,
      Param.AxisAccess s q ∧ ∀ x (z : Fin (k x) → ℝ),
      (∀ i, Live (M x) (N x) (axis (M x) (N x) (q x i) z)) ∧
      ∀ v y, ((0:ℝ),y) ∈ closure (stationary (d x) (F x (params z v))) →
        ∀ i, Extremum.twoValue (N x) (M x) (axis (M x) (N x) (q x i) z) v (y i) = 0 := by
  have dim := (Space.unaryConst s 1).unaryAdd hk
  have hk' := dim.unaryAdd (Space.unaryConst s 1)
  have hD := (Short.const s 2).mul (Short.ofUnary hd)
  let rhs := fun x => Syntax.rhs (1+k x) (n x) (d x) (f x)
  have read : Param.ReadRHS s rhs := by
    intro Y u x i ctx hi
    exact Syntax.rhs_space (dim.lift x ctx) (hn.lift x ctx) (hd.lift x ctx) (hf.lift x ctx) hi
  obtain ⟨p,e,c,A,hp,he,hc,hA,pos,deg,sol⟩ := Param.grid hk' hn hD read
    (fun x i _ => Syntax.rhs_extend_degree _ _ _ _ i (bound x) _)
  have hL := hD.succ.radixPow (hk'.unaryAdd hn)
  obtain ⟨M,N,hM,hN,q,hq,law⟩ := construct_all (p:=p) (e:=e) (c:=c)
    hk' hn hD hD hL hA (fun x => (pos x).ne') hp he hc deg
  refine ⟨M,N,hM,hN,q,hq,fun x z => ⟨fun i => live_axis z (law x i).1,?_⟩⟩
  intro v y lim i
  have a : Param.AxisLaw (1+k x) (n x) (d x) (M x) (N x) (f x) i (q x i) := by
    intro T w eq
    exact (law x i).2 T _ (sol x T w eq) (w i.val) rfl
  exact through (ok x) a z v y lim

#print axioms axes
end
end Bridge.Workspace.Triangular.LocalAxis
