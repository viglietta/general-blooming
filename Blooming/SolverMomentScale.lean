import SolverIntFamily
import SolverWalkProduct

namespace Bridge.Workspace.Grid
open Complexity Finset

def Moments (D : ℕ) (w : ℕ → ℕ → ℤ) : Prop :=
  ∀ r, w r (D+1) ≠ 0 ∧ ∀ p ≤ D,
    (∑ u ∈ range (D+1), (u : ℤ)^p * w r u) = if p = r then w r (D+1) else 0

def scale (D : ℕ) (w : ℕ → ℕ → ℤ) : ℤ :=
  (∏ r ∈ range (D+1), w r (D+1))^2

def coeff (D : ℕ) (w : ℕ → ℕ → ℤ) (r u : ℕ) : ℤ :=
  w r u * w r (D+1) * ∏ t ∈ range (D+1), if t = r then 1 else (w t (D+1))^2

section Identity
variable {D : ℕ} {w : ℕ → ℕ → ℤ} {r p : ℕ}

theorem scale_pos (h : Moments D w) : 0 < scale D w :=
  sq_pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (h i).1))

theorem scale_real_pos (h : Moments D w) : (0 : ℝ) < scale D w :=
  Int.cast_pos.mpr (scale_pos h)

private theorem scale_split (w : ℕ → ℕ → ℤ) (hr : r ≤ D) :
    w r (D+1) * w r (D+1) * (∏ t ∈ range (D+1), if t = r then 1 else (w t (D+1))^2) =
      scale D w := by
  have e : (∏ t ∈ range (D+1), if t = r then w t (D+1) * w t (D+1) else 1) =
      w r (D+1) * w r (D+1) :=
    prod_ite_eq_of_mem' _ _ (fun t => w t (D+1) * w t (D+1)) (mem_range.mpr (by omega))
  rw [← e,scale,sq,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  by_cases h : t = r <;> simp [h,sq]

theorem coeff_moment_int (h : Moments D w) (hr : r ≤ D) (hp : p ≤ D) :
    (∑ u ∈ range (D+1), (u : ℤ)^p * coeff D w r u) =
      if p = r then scale D w else 0 := by
  simp only [coeff,← mul_assoc,← sum_mul]
  rw [(h r).2 _ hp]
  split
  · exact scale_split w hr
  · simp

theorem coeff_moment (h : Moments D w) (hr : r ≤ D) (hp : p ≤ D) :
    (∑ u ∈ range (D+1), (u : ℝ)^p * (coeff D w r u : ℝ)) =
      if p = r then (scale D w : ℝ) else 0 := by
  have e := congrArg (fun z : ℤ => (z : ℝ)) (coeff_moment_int h hr hp)
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,apply_ite,Int.cast_zero] using e
end Identity

section Machine
variable {X : Type} {s : X → Word} {D : X → ℕ} {w : X → ℕ → ℕ → ℤ}

theorem scale_space (hd : Short s D) (hw : Walk.Entries s w) :
    ExactInt s (fun x => scale (D x) (w x)) := by
  have col : IntFamily s (fun x i => w x i (D x+1)) := by
    intro Y u x i hx hi
    exact hw x hx hi (hd.succ.lift x hx)
  exact (col.prod hd.succ).pow (Short.const s 2)

theorem coeff_space (hd : Short s D) (hw : Walk.Entries s w) :
    Walk.Entries s (fun x => coeff (D x) (w x)) := by
  intro Y u x r j ctx hr hj
  have n := hd.succ.lift x ctx
  have other : IntFamily u (fun y t => if t = r y then 1 else (w (x y) t (D (x y)+1))^2) := by
    intro Z v y t hy ht
    have b := hw (x ∘ y) (ctx.lift y hy) ht (n.lift y hy)
    apply (ExactInt.cond (ht.eq_bit (hr.lift y hy)) (ExactInt.const v 1)
      (b.pow (Short.const v 2))).change
    intro z
    simp
  exact ((hw x ctx hr hj).mul (hw x ctx hr n)).mul (other.prod n)
end Machine

#print axioms scale_pos
#print axioms coeff_moment
#print axioms scale_space
#print axioms coeff_space
end Bridge.Workspace.Grid
