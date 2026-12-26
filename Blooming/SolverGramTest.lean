import SolverGramFeatures
import SolverRealKernelSpace
import SolverRadixSpace

namespace Bridge.Workspace.Walk
open Finset

theorem realKernel_fin (m n : ℕ) (A : ℕ → ℕ → ℤ) (B : ℕ → ℤ) :
    RealKernel m n A B ↔ ∃ v : Fin n → ℝ,
      (∀ i : Fin m, ∑ j, (A i.val j.val : ℝ) * v j = 0) ∧
      ∑ j, (B j.val : ℝ) * v j ≠ 0 := by
  constructor
  · rintro ⟨v,h,e⟩
    refine ⟨fun j => v j.val,fun i => ?_,?_⟩
    · rw [Fin.sum_univ_eq_sum_range (fun j => (A i.val j : ℝ) * v j)]
      exact h i.val i.isLt
    · rw [Fin.sum_univ_eq_sum_range (fun j => (B j : ℝ) * v j)]
      exact e
  · rintro ⟨v,h,e⟩
    let w (i : ℕ) := if hi : i < n then v ⟨i,hi⟩ else 0
    have dot (f : ℕ → ℤ) : dotReal n f w = ∑ j, (f j.val : ℝ) * v j := by
      rw [dotReal,← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by simp [w]
    refine ⟨w,fun i hi => ?_,?_⟩
    · rw [dot]
      exact h ⟨i,hi⟩
    · rwa [dot]
end Bridge.Workspace.Walk

namespace FiniteDrawing.FiniteZero.Features
open Complexity Bridge.Workspace

theorem gram_kernel {α : Type} [Fintype α] {d k : ℕ} (σ : α → Fin d → ℤ)
    (ternary : ∀ a i, σ a i = -1 ∨ σ a i = 0 ∨ σ a i = 1)
    (inj : Function.Injective σ) (card : Fintype.card α ≤ 2^k) (p : α → ℤ) :
    (∃ a, p a = 0) ↔ Walk.RealKernel (count d k) (count d k)
      (fun i j => ∑ a, p a * codeValue k (σ a) i * codeValue k (σ a) j)
      (fun i => ∑ a, codeValue k (σ a) i) := by
  rw [Walk.realKernel_fin]
  exact gram_packed_iff σ ternary inj card p

variable {X : Type} {s : X → Word} {d k : X → ℕ}

theorem count_short (hd : Short s d) (hk : Space s (fun x => Bridge.Emit.ones (k x))) :
    Short s (fun x => count (d x) (k x)) :=
  hd.succ.radixPow ((Space.unaryConst s 2).unaryMul hk)

open scoped Classical in
theorem gram_space {α : X → Type} [∀ x, Fintype (α x)]
    (σ : ∀ x, α x → Fin (d x) → ℤ) (p : ∀ x, α x → ℤ)
    (hd : Short s d) (hk : Space s (fun x => Bridge.Emit.ones (k x)))
    (ternary : ∀ x a i, σ x a i = -1 ∨ σ x a i = 0 ∨ σ x a i = 1)
    (inj : ∀ x, Function.Injective (σ x)) (card : ∀ x, Fintype.card (α x) ≤ 2^(k x))
    (hA : Walk.Entries s (fun x i j => ∑ a,
      p x a * codeValue (k x) (σ x a) i * codeValue (k x) (σ x a) j))
    (hB : IntFamily s (fun x i => ∑ a, codeValue (k x) (σ x a) i)) :
    Space s (fun x => [decide (∃ a, p x a = 0)]) := by
  have hc := count_short hd hk
  apply (Walk.Entries.real_kernel
      (A:=fun x i j => ∑ a, p x a * codeValue (k x) (σ x a) i * codeValue (k x) (σ x a) j)
      (B:=fun x i => ∑ a, codeValue (k x) (σ x a) i) hA hB hc hc).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact (gram_kernel (σ x) (ternary x) (inj x) (card x) (p x)).symm

#print axioms gram_space
end FiniteDrawing.FiniteZero.Features
