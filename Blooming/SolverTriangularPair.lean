import SolverTriangularWeights

namespace Bridge.Workspace.Triangular.Fixed
open Rewrite Finset
noncomputable section

def heads (d : ℕ → ℕ) (u : ℕ) := if u % 2 = 0 then 1 else d (u/2)

def scalars (d : ℕ → ℕ) (e : Powers) (c : Coefs) (u t : ℕ) : ℤ :=
  let i := u/2
  if u % 2 = 0 then if e i t i = d i then c i t else 0
  else if e i t i < d i then -c i t else 0

def homogeneous (H : ℕ) (d : ℕ → ℕ) (e : Powers) (u t j : ℕ) :=
  let i := u/2
  let l := j/2
  let r := e i t i % d i
  if l < i then if j % 2 = 0 then H - e i t l else e i t l
  else if l = i then if u % 2 = 0 then 0
       else if j % 2 = 0 then d i - 1 - r else r
  else 0

structure Format (k H L : ℕ) (d : ℕ → ℕ) (e : Powers) : Prop where
  positive : 0 < H
  order : ∀ i < k, 0 < d i ∧ d i ≤ H
  prior : ∀ i < k, ∀ t < L, ∀ j < i, e i t j ≤ H

variable {k H L : ℕ} {d : ℕ → ℕ} {e : Powers}

theorem Format.shape (h : Format k H L d e) :
    TriangularShape (2*k) H L (heads d) (homogeneous H d e) := by
  constructor
  · intro u hu
    have le := (h.order (u/2) (by omega)).2
    unfold heads
    split
    · exact h.positive
    · exact le
  · intro u hu t _
    have pos := (h.order (u/2) (by omega)).1
    by_cases a : u % 2 = 0
    · simp [homogeneous,heads,a]
    · simp only [homogeneous,heads,a,lt_self_iff_false,↓reduceIte]
      exact Nat.mod_lt _ pos
  · intro u hu t ht j hj
    have iu : u/2 < k := by omega
    by_cases a : j/2 < u/2
    · have le := h.prior _ iu _ ht _ a
      simp only [homogeneous,a,↓reduceIte]
      split <;> omega
    · have le := (h.order _ iu).2
      have lt := Nat.mod_lt (e (u/2) t (u/2)) (h.order _ iu).1
      simp only [homogeneous,a,↓reduceIte]
      split_ifs <;> omega
  · intro u _ t _ j hj _
    simp only [homogeneous]
    split_ifs <;> omega

theorem prod_pairs (n : ℕ) (p : ℕ → ℝ) :
    (∏ j ∈ range (2*n), p j) = ∏ j ∈ range n, (p (2*j) * p (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,prod_range_succ,ih,mul_assoc]

def pair (s x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then s (j/2) else x (j/2) * s (j/2)

@[simp] theorem pair_even (s x : ℕ → ℝ) (j : ℕ) : pair s x (2*j) = s j := by
  simp [pair]

@[simp] theorem pair_odd (s x : ℕ → ℝ) (j : ℕ) : pair s x (2*j+1) = x j * s j := by
  have a : (2*j+1) % 2 ≠ 0 := by omega
  simp only [pair,a,↓reduceIte,show (2*j+1)/2 = j by omega]

#print axioms Format.shape
end
end Bridge.Workspace.Triangular.Fixed
