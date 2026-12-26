import SolverTriangularPairEval

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Finset
noncomputable section

def leading (L : ℕ) (d : ℕ → ℕ) (e : Powers) (c : Coefs) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ t ∈ range L, if e i t i = d i then (c i t : ℝ) * mon i x (e i t) else 0

def lower (L : ℕ) (d : ℕ → ℕ) (e : Powers) (c : Coefs) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ t ∈ range L, if e i t i < d i then (c i t : ℝ) * mon i x (e i t) * x i ^ e i t i else 0

structure Solves (k L : ℕ) (d : ℕ → ℕ) (e : Powers) (c : Coefs) (x : ℕ → ℝ) : Prop where
  nz : ∀ i < k, leading L d e c x i ≠ 0
  root : ∀ i < k, leading L d e c x i * x i ^ d i = -lower L d e c x i

def factorSeq (H : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => factorSeq H f i * (f i * factorSeq H f i)^H

theorem denominator {k H : ℕ} {f : ℕ → ℝ} (nz : ∀ i < k, f i ≠ 0) :
    ∃ s : ℕ → ℝ, (∀ i < k, s i ≠ 0) ∧ ∀ i, s i = f i * ∏ j ∈ range i, s j ^ H := by
  let s (i) := f i * factorSeq H f i
  have nonzero (i : ℕ) (hi : i ≤ k) : factorSeq H f i ≠ 0 := by
    induction i with
    | zero => simp [factorSeq]
    | succ i ih =>
      have a := ih (by omega)
      exact mul_ne_zero a (pow_ne_zero H (mul_ne_zero (nz i hi) a))
  have unroll (i : ℕ) : factorSeq H f i = ∏ j ∈ range i, s j ^ H := by
    induction i with
    | zero => simp [factorSeq]
    | succ i ih => rw [prod_range_succ,← ih]; rfl
  exact ⟨s,fun i hi => mul_ne_zero (nz i hi) (nonzero i hi.le),fun i => congrArg (f i * ·) (unroll i)⟩

variable {k H L : ℕ} {d : ℕ → ℕ} {e : Powers} {c : Coefs} {x : ℕ → ℝ}

theorem Format.even (h : Format k H L d e) (s : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    (∑ t ∈ range L, (scalars d e c (2*i) t : ℝ) *
      mon (2*k) (pair s x) (homogeneous H d e (2*i) t)) =
      leading L d e c x i * ∏ j ∈ range i, s j ^ H := by
  rw [leading,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have q : 2*i/2 = i := by omega
  have a : (2*i)%2 = 0 := by omega
  rw [h.expansion s x hi (mem_range.mp ht) _ q]
  by_cases eq : e i t i = d i <;> simp [scalars,q,a,eq,mul_assoc]

theorem Format.odd (h : Format k H L d e) (s : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    (∑ t ∈ range L, (scalars d e c (2*i+1) t : ℝ) *
      mon (2*k) (pair s x) (homogeneous H d e (2*i+1) t)) =
      -lower L d e c x i * (∏ j ∈ range i, s j ^ H) * s i ^ (d i - 1) := by
  rw [lower,← sum_neg_distrib,sum_mul,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have q : (2*i+1)/2 = i := by omega
  have a : (2*i+1)%2 ≠ 0 := by omega
  rw [h.expansion s x hi (mem_range.mp ht) _ q]
  by_cases lt : e i t i < d i
  · simp only [scalars,q,a,lt,↓reduceIte,Int.cast_neg,Nat.mod_eq_of_lt lt]
    ring
  · simp [scalars,q,lt]

theorem Format.convert (h : Format k H L d e) (sol : Solves k L d e c x) :
    ∃ s : ℕ → ℝ, (∀ i < k, s i ≠ 0) ∧
      Satisfies (2*k) L (heads d) (homogeneous H d e) (scalars d e c) (pair s x) := by
  obtain ⟨s,nz,eq⟩ := denominator (H:=H) sol.nz
  refine ⟨s,nz,?_⟩
  intro u hu
  obtain ⟨i,hi,side⟩ : ∃ i < k, u = 2*i ∨ u = 2*i+1 := ⟨u/2,by omega,by omega⟩
  rcases side with rfl|rfl
  · have one : heads d (2*i) = 1 := by simp [heads]
    rw [one,pow_one,pair_even,h.even s hi,eq i]
  · have order : heads d (2*i+1) = d i := by
      simp only [heads,show (2*i+1)%2 ≠ 0 by omega,show (2*i+1)/2 = i by omega,↓reduceIte]
    have split : s i ^ d i = (leading L d e c x i * ∏ j ∈ range i, s j ^ H) *
        s i ^ (d i - 1) := by
      have pos := (h.order i hi).1
      rw [← eq i,← pow_succ',Nat.sub_add_cancel pos]
    rw [order,pair_odd,h.odd s hi,← sol.root i hi,mul_pow,split]
    ring

#print axioms Format.convert
end
end Bridge.Workspace.Triangular.Fixed
