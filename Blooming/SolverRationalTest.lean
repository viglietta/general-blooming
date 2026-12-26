import SolverIntFamily
import SolverHomogenize

namespace Bridge.Workspace
open Complexity

variable {X : Type} {s : X → Word} {f : X → ℕ → ℤ} {d : X → ℕ} {p q : X → ℤ}

theorem IntFamily.homogenize (h : IntFamily s f) (hd : Short s d)
    (hp : ExactInt s p) (hq : ExactInt s q) :
    ExactInt s (fun x => homog (f x) (d x) (p x) (q x)) := by
  have a : IntFamily s (fun x j => f x j * p x ^ j * q x ^ (d x-j)) := by
    intro Y u x j hx hj
    exact ((h x hx hj).mul ((hp.lift x hx).pow hj)).mul
      ((hq.lift x hx).pow ((hd.lift x hx).sub hj))
  exact a.sum hd.succ

noncomputable def valueAt (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) : ℝ :=
  ∑ j : Fin (d+1), (f j.val : ℝ) * ((p:ℝ)/(q:ℝ))^j.val

theorem negative_iff (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) (pos : 0 < q) :
    valueAt f d p q < 0 ↔ homog f d p q < 0 := by
  have a : (0:ℝ) < (q:ℝ)^d := by positivity
  have e : (homog f d p q : ℝ) = (q:ℝ)^d * valueAt f d p q := homog_fin f d p q pos
  rw [← mul_lt_mul_iff_right₀ a,← e,mul_zero]
  norm_cast

theorem vanishes_iff (f : ℕ → ℤ) (d : ℕ) (p q : ℤ) (pos : 0 < q) :
    valueAt f d p q = 0 ↔ homog f d p q = 0 := by
  have a : (0:ℝ) < (q:ℝ)^d := by positivity
  have e : (homog f d p q : ℝ) = (q:ℝ)^d * valueAt f d p q := homog_fin f d p q pos
  rw [← mul_right_inj' a.ne',← e,mul_zero]
  norm_cast

theorem value_negative {f : Word → ℕ → ℤ} {d : Word → ℕ} {p q : Word → ℤ}
    (h : IntFamily id f) (hd : Short id d) (hp : ExactInt id p) (hq : ExactInt id q)
    (pos : ∀ x, 0 < q x) :
    TapeSpace.InPSPACE (fun x => valueAt (f x) (d x) (p x) (q x) < 0) :=
  (language_iff _).mpr ⟨_,(h.homogenize hd hp hq).sign,
    fun x => (negative_iff _ _ _ _ (pos x)).trans (decide_eq_true_iff.symm)⟩
theorem value_vanishes {f : Word → ℕ → ℤ} {d : Word → ℕ} {p q : Word → ℤ}
    (h : IntFamily id f) (hd : Short id d) (hp : ExactInt id p) (hq : ExactInt id q)
    (pos : ∀ x, 0 < q x) :
    TapeSpace.InPSPACE (fun x => valueAt (f x) (d x) (p x) (q x) = 0) :=
  (language_iff _).mpr ⟨_,(h.homogenize hd hp hq).eq_bit (ExactInt.const id 0),
    fun x => (vanishes_iff _ _ _ _ (pos x)).trans (decide_eq_true_iff.symm)⟩

#print axioms IntFamily.homogenize
#print axioms value_negative
#print axioms value_vanishes
end Bridge.Workspace
