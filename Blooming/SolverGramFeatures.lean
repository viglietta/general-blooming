import SolverFeatures
import SolverRadix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace FiniteDrawing.FiniteZero.Features
open Finset Bridge.Workspace

variable {α ι : Type} {m k d : ℕ}

noncomputable def response (φ : Fin m → α → ℤ) (v : Fin m → ℝ) (a : α) :=
  ∑ i, (φ i a : ℝ) * v i

section
variable [Fintype α] (φ : Fin m → α → ℤ) (p : α → ℤ)

def gram (i j : Fin m) : ℤ := ∑ a, p a * φ i a * φ j a

def total (i : Fin m) : ℤ := ∑ a, φ i a

theorem gram_action (v : Fin m → ℝ) (i : Fin m) :
    ∑ j, (gram φ p i j : ℝ) * v j =
    ∑ a, ((p a : ℝ) * response φ v a) * (φ i a : ℝ) := by
  simp only [gram,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  simp only [response,mul_sum,sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ac_rfl

theorem total_action (v : Fin m → ℝ) :
    ∑ i, (total φ i : ℝ) * v i = ∑ a, response φ v a := by
  simp only [total,Int.cast_sum,sum_mul,response]
  rw [sum_comm]

end

section
variable [Fintype α] (σ : α → ι → ℤ)
  (ternary : ∀ a i, σ a i = -1 ∨ σ a i = 0 ∨ σ a i = 1)
  (inj : Function.Injective σ) (card : Fintype.card α ≤ 2^k)
  (φ : Fin m → α → ℤ)
  (listed : ∀ l : List ι, l.length ≤ 2*k → ∃ i, ∀ a, φ i a = (l.map (σ a)).prod)
include ternary inj card listed

theorem represent (target : α → ℝ) : ∃ v, ∀ a, response φ v a = target a := by
  have full : Submodule.span ℝ (Set.range fun i => fun a => (φ i a : ℝ)) = ⊤ := by
    apply top_unique
    rw [← span (R:=ℝ) σ ternary inj card]
    apply Submodule.span_mono
    rintro _ ⟨l,rfl⟩
    obtain ⟨i,eq⟩ := listed l.val l.property
    exact ⟨i, funext fun a => congrArg (fun t : ℤ => (t:ℝ)) (eq a)⟩
  have mem : target ∈ Submodule.span ℝ (Set.range fun i => fun a => (φ i a : ℝ)) := by
    rw [full]
    trivial
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨v,fun a => ?_⟩
  have e : (∑ i, v i • (fun b => (φ i b : ℝ))) a = target a := congrFun hv a
  rw [Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  exact Eq.trans (sum_congr rfl fun i _ => mul_comm _ _) e

theorem gram_iff (p : α → ℤ) :
    (∃ a, p a = 0) ↔ ∃ v : Fin m → ℝ,
      (∀ i, ∑ j, (gram φ p i j : ℝ) * v j = 0) ∧
      ∑ i, (total φ i : ℝ) * v i ≠ 0 := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨v,eq⟩ := represent σ ternary inj card φ listed (fun a => if a = z then 1 else 0)
    refine ⟨v,fun i => ?_,?_⟩
    · rw [gram_action]
      apply sum_eq_zero
      intro a _
      by_cases h : a = z <;> simp [eq,h,hz]
    · simp [total_action,eq]
  · rintro ⟨v,ker,ne⟩
    have zero := separate σ ternary inj card (fun a => (p a:ℝ) * response φ v a) (by
      intro l hl
      obtain ⟨i,e⟩ := listed l hl
      have h := ker i
      rw [gram_action] at h
      simp_rw [e] at h
      exact h)
    by_contra! never
    apply ne
    rw [total_action]
    apply sum_eq_zero
    intro a _
    exact (mul_eq_zero.mp (zero a)).resolve_left (Int.cast_ne_zero.mpr (never a))
end

def count (d k : ℕ) := (d+1)^(2*k)

def token (s : Fin d → ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => if h : i < d then s ⟨i,h⟩ else 1

def codeValue (k : ℕ) (s : Fin d → ℤ) (i : ℕ) : ℤ :=
  ∏ t ∈ range (2*k), token s (Radix.get (d+1) i t)

def packed (σ : α → Fin d → ℤ) (k : ℕ) (i : Fin (count d k)) (a : α) : ℤ :=
  codeValue k (σ a) i.val

private def symbol : List (Fin d) → ℕ → ℕ
  | [], _ => 0
  | j :: _, 0 => j.val+1
  | _ :: l, i+1 => symbol l i

private theorem symbol_lt (l : List (Fin d)) (i : ℕ) : symbol l i < d+1 := by
  induction l generalizing i with
  | nil => simp [symbol]
  | cons j l ih =>
    cases i with
    | zero => exact Nat.succ_lt_succ j.isLt
    | succ i => exact ih i

private theorem prod_symbols (s : Fin d → ℤ) (l : List (Fin d)) (n : ℕ) (le : l.length ≤ n) :
    ∏ t ∈ range n, token s (symbol l t) = (l.map s).prod := by
  induction n generalizing l with
  | zero => cases l <;> simp_all
  | succ n ih =>
    cases l with
    | nil => simp [symbol,token]
    | cons j l =>
      rw [prod_range_succ']
      have h := ih l (Nat.le_of_succ_le_succ le)
      change (∏ i ∈ range n, token s (symbol l i)) * token s (j.val+1) = _
      rw [h,List.map_cons,List.prod_cons,mul_comm]
      simp [token,j.isLt]

theorem packed_lists (σ : α → Fin d → ℤ) (k : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2*k) :
    ∃ i, ∀ a, packed σ k i a = (l.map (σ a)).prod := by
  have hb : 0 < d+1 := Nat.succ_pos _
  have hp : ∀ t < 2*k, symbol l t < d+1 := fun t _ => symbol_lt l t
  refine ⟨⟨Radix.pack (d+1) (2*k) (symbol l),Radix.pack_lt _ _ _ hb hp⟩,fun a => ?_⟩
  unfold packed codeValue
  rw [← prod_symbols (σ a) l (2*k) hl]
  apply prod_congr rfl
  intro i hi
  rw [Radix.get_pack _ _ _ hb hp i (mem_range.mp hi)]

theorem gram_packed_iff [Fintype α] (σ : α → Fin d → ℤ)
    (ternary : ∀ a i, σ a i = -1 ∨ σ a i = 0 ∨ σ a i = 1)
    (inj : Function.Injective σ) (card : Fintype.card α ≤ 2^k) (p : α → ℤ) :
    (∃ a, p a = 0) ↔ ∃ v : Fin (count d k) → ℝ,
      (∀ i, ∑ j, (gram (packed σ k) p i j : ℝ) * v j = 0) ∧
      ∑ i, (total (packed σ k) i : ℝ) * v i ≠ 0 :=
  gram_iff σ ternary inj card (packed σ k) (packed_lists σ k) p

#print axioms gram_packed_iff
end FiniteDrawing.FiniteZero.Features
