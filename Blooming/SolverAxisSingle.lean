import SolverAxisRelation
import SolverUniformAxes
import SolverExtremumFamily

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Emit (ones)
noncomputable section

open Finset
def output (M a : ℕ) (c : Polar.Table) : Polar.Table :=
  fun b u => c (a*(M+1)+u) b

theorem axis_single (M N a : ℕ) (c : Polar.Table) (t v : ℝ) :
    axisRow N c M (fun _ : Fin 1 => t) v a =
      Extremum.twoValue N M (fun b u => (output M a c b u : ℝ)) t v := by
  unfold axisRow Extremum.twoValue Thom.value
  refine sum_congr rfl fun b _ => congrArg (· * v ^ b) ?_
  rw [coeff,pow_one]
  refine sum_congr rfl fun u hu => ?_
  have h := mem_range.mp hu
  simp [output,Formula.extend,Rewrite.digits,Radix.get,Nat.mod_eq_of_lt h]

def Bivariate (M N : ℕ) (c : Polar.Table) (t v : ℝ) :=
  Extremum.twoValue N M (fun b u => (c b u : ℝ)) t v

def BivarNZ (M N : ℕ) (c : Polar.Table) :=
  ∃ b ≤ N, ∃ u ≤ M, c b u ≠ 0

variable {X : Type} {s : X → Word} {n d : X → ℕ} {f : X → Term}
    {F : ∀ x, ℝ → (Fin (n x) → ℝ) → ℝ}

def paramBound (n d : ℕ) := extent 2 n (2*d) (2*d)
def coordBound (n d : ℕ) := Polar.order n (2*d+1)

theorem single {i : ∀ x, Fin (n x)} (hi : Short s (fun x => (i x).val))
    (hn : Space s (fun x => ones (n x))) (hd : Space s (fun x => ones (d x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (bound : ∀ x, (f x).toData.size + 2 ≤ 2*d x)
    (ok : ∀ x (p : Fin 1 → ℝ) t z y, (f x).eval (Syntax.env p t z y) = F x (p 0) z) :
    let M := fun x => paramBound (n x) (d x)
    let N := fun x => coordBound (n x) (d x)
    ∃ g, Walk.Entries s g ∧ ∀ x, BivarNZ (M x) (N x) (g x) ∧
      ∀ t z, ((0 : ℝ),z) ∈ closure (stationary (d x) (F x t)) →
        Bivariate (M x) (N x) (g x) t (z (i x)) = 0 := by
  intro M N
  have h1 := Space.unaryConst s 1
  obtain ⟨hM,hN,q,hq,law⟩ := axis_relation (i:=i) hi h1 hn hd hf bound
  obtain ⟨a,b,_,_,hg,_,lead⟩ := select_space h1 hM hN hq (fun x => (law x).1)
  refine ⟨fun x => output (M x) (a x) (q x),?_,fun x => ⟨?_,?_⟩⟩
  · intro Y v x j u ctx hj hu
    simpa only [output,pow_one,M,paramBound] using hg x ctx hu hj
  · obtain ⟨u,lt,ne⟩ := (lead x).nz
    rw [pow_one] at lt ne
    exact ⟨_,(lead x).right,u,Nat.le_of_lt_succ lt,ne⟩
  · intro t z lim
    unfold Bivariate
    rw [← axis_single]
    exact axis_zero (F:=fun p => F x (p 0)) (ok x) (law x).2 (lead x) _ z lim

#print axioms single

end
end Bridge.Workspace.Param
