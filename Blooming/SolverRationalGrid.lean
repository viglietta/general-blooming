import SolverRationalClear
import SolverWeightFamily
import SolverPolyInputs

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

variable {X : Type} {s : X → Word} {n i : X → ℕ}

def atNat (c : ℕ → ℤ) (n u : ℕ) : ℤ := ∑ j ∈ range (n+1), c j * (u : ℤ)^j

theorem atNat_real {P : Poly} {M : ℕ} (dp : natDegree P ≤ M)
    {c : ℕ → ℤ} (hc : ∀ j, (c j : ℝ) = P.coeff j) (u : ℕ) :
    (atNat c M u : ℝ) = P.eval (u : ℝ) := by
  rw [eval_value dp]
  simp only [atNat,value,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hc]

theorem atNat_space {c : X → ℕ → ℤ} (hc : IntFamily s c) (hn : Short s n) (hi : Short s i) :
    ExactInt s (fun x => atNat (c x) (n x) (i x)) := by
  have row : IntFamily s (fun x j => c x j * (i x : ℤ)^j) := by
    intro Y u x j hx hj
    exact (hc x hx hj).mul ((hi.lift x hx).exactInt.pow hj)
  exact row.sum hn.succ

theorem interpolate_access (hn : Short s n) {F : X → ℝ → ℝ} (hf : ∀ x, Bounded (n x) (F x))
    {v : X → ℕ → ℤ} (hv : IntFamily s v) (he : ∀ x u, (v x u : ℝ) = F x u) :
    ∃ P : X → Poly, PolyAccess s P ∧ (∀ x, natDegree (P x) ≤ n x) ∧
      ∀ x a, signed ((P x).eval a) = signed (F x a) := by
  obtain ⟨w,hw,spec⟩ := Grid.family hn
  have table : Walk.Entries s (fun x => Grid.coeff (n x) (w x)) :=
    Grid.coeff_space (w:=w) hn hw
  let c (x : X) (j : ℕ) := ∑ u ∈ range (n x+1), v x u * Grid.coeff (n x) (w x) j u
  have hc : IntFamily s c := by
    intro Y u x j hx hj
    have row : IntFamily u (fun y i => v (x y) i * Grid.coeff (n (x y)) (w (x y)) (j y) i) := by
      intro Z t y i hy hi
      have ctx := hx.lift y hy
      exact (hv (x ∘ y) ctx hi).mul (table (x ∘ y) ctx (hj.lift y hy) hi)
    exact row.sum (hn.succ.lift x hx)
  refine ⟨fun x => fromCoeffs (n x) (c x),PolyAccess.ofCoeffs (f:=c) hn hc,
    fun x => fromCoeffs_degree _ _,?_⟩
  intro x a
  rw [fromCoeffs_value,value]
  simp only [c,Int.cast_sum,Int.cast_mul,he]
  rw [(hf x).interpolate (spec x),signed_mul,signed_pos (Grid.scale_real_pos (spec x)),one_mul]

#print axioms interpolate_access
end
end FiniteDrawing.FiniteZero.Thom.Rational
