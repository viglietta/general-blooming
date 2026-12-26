import SolverDegree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

namespace FiniteDrawing.FiniteZero

namespace RootBox
variable {ι A : Type} [Fintype ι]
noncomputable def mono (x : A → ι → ℝ) (p : ι → ℕ) (a : A) := ∏ i, x a i ^ p i

def total (p : ι → ℕ) := ∑ i, p i

theorem mono_add (x : A → ι → ℝ) (p q : ι → ℕ) (a : A) :
    mono x (p+q) a = mono x p a * mono x q a := by
  simp only [mono,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem total_add (p q : ι → ℕ) : total (p+q) = total p + total q := by
  simp only [total,Pi.add_apply,Finset.sum_add_distrib]

variable [DecidableEq ι]

def unitPower (i : ι) (n : ℕ) : ι → ℕ := fun j => if j = i then n else 0

theorem mono_unit (x : A → ι → ℝ) (i : ι) (n : ℕ) (a : A) :
    mono x (unitPower i n) a = x a i ^ n := by
  unfold mono
  rw [Finset.prod_eq_single i]
  · simp [unitPower]
  · intro j _ ne
    simp [unitPower,ne]
  · simp

theorem total_unit (i : ι) (n : ℕ) : total (unitPower i n) = n := by
  simp [unitPower,total]

omit [DecidableEq ι] in

theorem weighted (x : A → ι → ℝ) (S : Submodule ℝ (A → ℝ))
    {d : ℕ} {f : (ι → ℝ) → ℝ} (hf : Degree d f) (z : A → ℝ)
    (h : ∀ p, total p ≤ d → (fun a => z a * mono x p a) ∈ S) :
    (fun a => z a * f (x a)) ∈ S := by
  classical
  induction hf generalizing z with
  | const c =>
    have u := h 0 (by simp [total])
    have hz : z ∈ S := by simpa [mono] using u
    simpa [Pi.smul_def,smul_eq_mul,mul_comm] using S.smul_mem c hz
  | coord i =>
    have u := h (unitPower i 1) (by rw [total_unit])
    simpa only [mono_unit,pow_one] using u
  | add _ _ hi hj =>
    simp only [mul_add]
    exact S.add_mem (hi z h) (hj z h)
  | @mul n m f g _ _ hi hj =>
    simp only [← mul_assoc]
    apply hj (fun a => z a * f (x a))
    intro p hp
    have u := hi (fun a => z a * mono x p a) (by
      intro q hq
      have v := h (p+q) (by rw [total_add]; omega)
      simpa only [mono_add,mul_assoc] using v)
    simpa only [mul_right_comm] using u
  | raise _ e hi => exact hi z fun p hp => h p (hp.trans e)

end RootBox

namespace RootBox
variable {ι A : Type} [Fintype ι]

noncomputable def generator (D : ℕ) (x : A → ι → ℝ) (p : ι → Fin (D+1)) :=
  mono x (fun i => (p i).val)
noncomputable def box (D : ℕ) (x : A → ι → ℝ) :=
  Submodule.span ℝ (Set.range (generator D x))

variable (D : ℕ) (f : ι → (ι → ℝ) → ℝ) (hf : ∀ i, Degree D (f i))
  (x : A → ι → ℝ) (he : ∀ a i, x a i ^ (D+1) = f i (x a))
include hf he

theorem lower (p : ι → ℕ) : mono x p ∈ box D x := by
  classical
  suffices ∀ m q, total q = m → mono x q ∈ box D x from this _ p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr
    by_cases small : ∀ i, r i < D+1
    · exact Submodule.subset_span (s:=Set.range (generator D x)) ⟨fun i => ⟨r i,small i⟩,rfl⟩
    obtain ⟨i,hi⟩ := not_forall.mp small
    let q := r - unitPower i (D+1)
    have pr : r = q + unitPower i (D+1) := by
      funext j
      change r j = r j - unitPower i (D+1) j + unitPower i (D+1) j
      symm
      apply Nat.sub_add_cancel
      by_cases e : j = i
      · subst j
        simpa [unitPower] using Nat.le_of_not_gt hi
      · simp [unitPower,e]
    rw [pr,total_add,total_unit] at hr
    have u := weighted x (box D x) (hf i) (mono x q) (by
      intro t ht
      have w := ih (total (q+t)) (by rw [total_add]; omega) (q+t) rfl
      simpa only [show mono x (q+t) = (fun a => mono x q a * mono x t a) from
        funext (mono_add x q t)] using w)
    have z : mono x r = fun a => mono x q a * f i (x a) := by
      funext a
      rw [pr,mono_add,mono_unit,he]
    rw [z]
    exact u

theorem polynomial_mem {g : (ι → ℝ) → ℝ} (hg : PolynomialFn g) :
    (fun a => g (x a)) ∈ box D x := by
  obtain ⟨_,u⟩ := hg
  have h := weighted x (box D x) u (fun _ => 1) (by
    intro p _
    simpa only [one_mul] using lower D f hf x he p)
  simpa only [one_mul] using h

#print axioms lower
#print axioms polynomial_mem
end RootBox
end FiniteDrawing.FiniteZero
