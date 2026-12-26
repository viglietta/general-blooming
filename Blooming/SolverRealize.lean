import SolverDegree
import SolverSection
import Mathlib.Data.Fintype.Sum

namespace FiniteDrawing.FiniteZero
open LeanCanny.ETR Signs
namespace Realize
variable {ι : Type} {u v : (ι → ℝ) → ℝ}

theorem const (x : ℝ) : PolynomialFn (ι:=ι) (fun _ => x) := ⟨_,.const x⟩
theorem coord (i : ι) : PolynomialFn (fun z => z i) := ⟨_,.coord i⟩
theorem add (a : PolynomialFn u) (b : PolynomialFn v) : PolynomialFn (fun z => u z + v z) := by
  obtain ⟨m,p⟩ := a
  obtain ⟨n,q⟩ := b
  exact ⟨max m n,.add (p.raise (le_max_left ..)) (q.raise (le_max_right ..))⟩
theorem mul (a : PolynomialFn u) (b : PolynomialFn v) : PolynomialFn (fun z => u z * v z) := by
  obtain ⟨m,p⟩ := a
  obtain ⟨n,q⟩ := b
  exact ⟨m+n,.mul p q⟩
theorem sub (a : PolynomialFn u) (b : PolynomialFn v) : PolynomialFn (fun z => u z - v z) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using add a (mul (const (-1)) b)
theorem square (a : PolynomialFn u) : PolynomialFn (fun z => (u z)^2) := by
  simpa only [sq] using mul a a

theorem sum {α : Type} (g : (ι → ℝ) → α → ℝ) (h : ∀ i, PolynomialFn (fun z => g z i))
    (s : Finset α) : PolynomialFn (fun z => ∑ i ∈ s, g z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (ι:=ι) 0
  | @insert i s hs ih => simpa only [Finset.sum_insert hs] using add (h i) ih

theorem evaluation {r : (ι → ℝ) → ℕ → ℝ} (h : ∀ j, PolynomialFn (fun z => r z j))
    (p : Term) : PolynomialFn (fun z => p.eval (r z)) := by
  induction p with
  | const x => exact const _
  | var i => exact h i
  | add _ _ a b => exact add a b
  | mul _ _ a b => exact mul a b

variable (n : ℕ) (f : Formula)
abbrev Index := (Fin n ⊕ Fin (tests f).length) ⊕ Fin n
def unpack (z : Index n f → ℝ) : Lifted n f × (Fin n → ℝ) :=
  ((fun i => z (.inl (.inl i)),fun i => z (.inl (.inr i))),fun i => z (.inr i))
def pack (w : Lifted n f × (Fin n → ℝ)) : Index n f → ℝ :=
  Sum.elim (Sum.elim w.1.1 w.1.2) w.2

theorem unpack_pack (w) : unpack n f (pack n f w) = w := rfl
theorem unpack_cont : Continuous (unpack n f) := by
  unfold unpack
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_ <;>
    exact continuous_pi fun _ => continuous_apply _

theorem env_poly (j : ℕ) : PolynomialFn (fun z => env n f (unpack n f z).1 j) := by
  unfold env Formula.extend
  split
  · exact coord _
  split
  · exact coord _
  exact const _

theorem box_poly (x : Fin n → ℝ) (r : ℝ) :
    PolynomialFn (fun z => box n f x r (unpack n f z)) := by
  unfold box
  apply add
  · exact square (evaluation (r:=fun z => env n f (unpack n f z).1) (env_poly n f) _)
  apply sum
  intro i
  exact square (sub (sub (const _) (square (sub (coord _) (const _)))) (square (coord _)))

end Realize

open Realize in
theorem realize (n : ℕ) (f : Formula) (x : Fin n → ℝ) (r : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : (ι → ℝ) → ℝ) (π : (ι → ℝ) → Lifted n f × (Fin n → ℝ)),
      PolynomialFn P ∧ Continuous π ∧ π '' {z | P z = 0} = {w | box n f x r w = 0} := by
  refine ⟨Index n f,inferInstance,_,unpack n f,box_poly n f x r,unpack_cont n f,?_⟩
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hw
    exact ⟨pack n f w,hw,unpack_pack n f w⟩

theorem localFinite_of_few
    (h : ∀ {ι : Type} [Fintype ι] {P : (ι → ℝ) → ℝ}, PolynomialFn P → Few {z | P z = 0})
    (n : ℕ) (f : Formula) : LocalFinite n f := by
  intro x r _
  obtain ⟨ι,fin,P,π,hp,c,e⟩ := realize n f x r
  rw [← e]
  exact (h hp).image c.continuousOn

#print axioms Realize.box_poly
#print axioms realize
#print axioms localFinite_of_few
end FiniteDrawing.FiniteZero
