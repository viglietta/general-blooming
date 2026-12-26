import SolverQDegree
import SolverFiber
import SolverRootMonomial

namespace FiniteDrawing.FiniteZero
open RootBox
variable {ι : Type} [Fintype ι]

abbrev Points (D : ℕ) (f : ι → (ι → ℝ) → ℝ) := ↥(roots D f)

noncomputable def feature (D : ℕ) (f : ι → (ι → ℝ) → ℝ) (a : ℕ) (p : ι → ℕ)
    (v : Points D f) : ℝ := (v.val.1⁻¹)^a * ∏ i, v.val.2 i ^ p i

theorem QDegree.weighted {A : Type} (x : A → ι → ℝ) (S : Submodule ℚ (A → ℝ))
    {d : ℕ} {f : (ι → ℝ) → ℝ} (hf : QDegree d f) (z : A → ℝ)
    (h : ∀ p, total p ≤ d → (fun a => z a * mono x p a) ∈ S) :
    (fun a => z a * f (x a)) ∈ S := by
  classical
  induction hf generalizing z with
  | const c =>
    have u := h 0 (by simp [total])
    have hz : z ∈ S := by simpa [mono] using u
    simpa [Pi.smul_def,Rat.smul_def,mul_comm] using S.smul_mem c hz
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

variable {D B : ℕ} {f : ι → (ι → ℝ) → ℝ}

theorem feature_add (a : ℕ) (p q : ι → ℕ) :
    feature D f a (p+q) =
      fun v => feature D f a p v * mono (fun v : Points D f => v.val.2) q v := by
  funext v
  simp only [feature,mono,Pi.add_apply,pow_add,Finset.prod_mul_distrib,mul_assoc]

theorem feature_step [DecidableEq ι] (a : ℕ) (p : ι → ℕ) (i : ι) :
    feature D f a (p+unitPower i (D+1)) =
      fun v => feature D f (a+1) p v * f i v.val.2 := by
  funext v
  simp only [feature_add,mono_unit]
  have e : v.val.2 i ^ (D+1) = v.val.1⁻¹ * f i v.val.2 := by
    rw [← v.property.2 i,inv_mul_cancel_left₀ v.property.1.ne']
  rw [e,feature,feature,pow_succ]
  ring

theorem feature_span (hf : ∀ i, QDegree D (f i)) (a : ℕ) (p : ι → ℕ)
    (h : a + ∑ i, p i ≤ B) :
    feature D f a p ∈ Submodule.span ℚ (Set.range
      (fun u : Fin (B+1) × (ι → Fin (D+1)) => feature D f u.1.val (fun i => (u.2 i).val))) := by
  classical
  let col := fun u : Fin (B+1) × (ι → Fin (D+1)) =>
    feature D f u.1.val (fun i => (u.2 i).val)
  let S := Submodule.span ℚ (Set.range col)
  suffices ∀ m b r, total r = m → b + m ≤ B → feature D f b r ∈ S from
    this _ a p rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b r hr hb
    by_cases small : ∀ i, r i < D+1
    · exact Submodule.subset_span (s:=Set.range col)
        ⟨(⟨b,by omega⟩,fun i => ⟨r i,small i⟩),rfl⟩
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
    rw [pr,feature_step]
    apply QDegree.weighted (fun v : Points D f => v.val.2) S (hf i)
    intro t ht
    rw [← feature_add]
    apply ih (total (q+t)) _ _ _ rfl
    · rw [total_add]; omega
    · rw [total_add]; omega

#print axioms QDegree.weighted
#print axioms feature_step
#print axioms feature_span
end FiniteDrawing.FiniteZero
