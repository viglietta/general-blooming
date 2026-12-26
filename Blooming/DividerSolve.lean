import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import GuardChord

noncomputable section
namespace SaddleMount.DividerSolve

abbrev Vec := Fin 4 → ℝ
def axis (j : Fin 4) : Vec := Pi.single j 1

structure Near (F : Vec →ᵃ[ℝ] Vec) (ε : ℝ) : Prop where
  origin : ∀ i, |F 0 i| ≤ ε
  basis : ∀ j i, |F (axis j) i - axis j i| ≤ ε

variable {F : Vec →ᵃ[ℝ] Vec} {x y : Vec} {ε M ρ : ℝ}

theorem affine (F : Vec →ᵃ[ℝ] Vec) (x : Vec) : F x = F.linear x + F 0 := by
  simpa using F.map_vadd (0 : Vec) x

theorem expand (L : Vec →ₗ[ℝ] Vec) (x : Vec) (i : Fin 4) :
    L x i = ∑ j, x j * L (axis j) i := by
  have h : ∑ j, x j • axis j = x := by
    funext k
    simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite]
  conv_lhs => rw [← h]
  rw [map_sum,Finset.sum_apply]
  simp

theorem Near.of_cube
    (h : ∀ x : Vec, (∀ i, |x i| ≤ 1) → ∀ i, |F x i - x i| ≤ ε) : Near F ε := by
  constructor
  · simpa using h 0 (by simp)
  · intro j
    apply h
    intro i
    unfold axis
    rw [Pi.single_apply]
    split <;> norm_num

theorem Near.nonneg (h : Near F ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h.origin 0)

theorem Near.linear_error (h : Near F ε) (hx : ∀ j, |x j| ≤ M) (i : Fin 4) :
    |F.linear x i - x i| ≤ 8*ε*M := by
  let L := F.linear - (LinearMap.id : Vec →ₗ[ℝ] Vec)
  have col (j : Fin 4) : |L (axis j) i| ≤ 2*ε := by
    have h₁ := h.basis j i
    rw [affine,Pi.add_apply] at h₁
    change |F.linear (axis j) i - axis j i| ≤ 2*ε
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp (h.origin i)]
  change |L x i| ≤ 8*ε*M
  rw [expand]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 4, M*(2*ε) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hx j) (col j) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
    _ = 8*ε*M := by simp; ring

theorem Near.inverse (h : Near F ε) (he : ε < 1/8)
    (hy : ∀ i, |F.linear x i| ≤ ρ) (j : Fin 4) :
    |x j| ≤ ρ/(1-8*ε) := by
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have mx (k : Fin 4) : |x k| ≤ |x i| := hmax k (Finset.mem_univ k)
  have e := h.linear_error mx i
  apply (mx j).trans
  rw [le_div_iff₀ (by linarith only [he] : 0 < 1-8*ε)]
  have q := abs_sub (F.linear x i) (F.linear x i - x i)
  rw [sub_sub_cancel] at q
  linarith only [hy i,e,q]

theorem Near.injective (h : Near F ε) (he : ε < 1/8) : Function.Injective F.linear := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hy : ∀ i, |F.linear x i| ≤ 0 := by simp [hx]
  funext i
  have b := h.inverse he hy i
  simpa using b

theorem Near.solve (h : Near F ε) (he : ε < 1/8) :
    ∃ x : Vec, F x = 0 ∧ (∀ y, F y = 0 → y = x) ∧ ∀ i, |x i| ≤ ε/(1-8*ε) := by
  have inj := h.injective he
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj (-(F 0))
  refine ⟨x,?_,?_,?_⟩
  · rw [affine,hx,neg_add_cancel]
  · intro y hy
    apply inj
    rw [hx]
    rw [affine] at hy
    exact eq_neg_of_add_eq_zero_left hy
  · apply h.inverse he
    intro i
    rw [hx,Pi.neg_apply,abs_neg]
    exact h.origin i

theorem Near.interior_zero (h : Near F ε) (he : ε ≤ 1/20) :
    ∃ x : Vec, F x = 0 ∧ (∀ y, F y = 0 → y = x) ∧
      ∀ i, |x i| ≤ 5*ε/3 ∧ |x i| ≤ 1/12 ∧ -1 < x i ∧ x i < 1 := by
  obtain ⟨x,hx,u,b⟩ := h.solve (by linarith only [he])
  have e : ε/(1-8*ε) ≤ 5*ε/3 := by
    rw [div_le_iff₀ (by linarith only [he] : 0 < 1-8*ε)]
    linarith only [mul_le_mul_of_nonneg_left he h.nonneg]
  refine ⟨x,hx,u,fun i => ?_⟩
  have a := (b i).trans e
  exact ⟨a,by linarith only [a,he],by linarith only [abs_le.mp a,he],
    by linarith only [abs_le.mp a,he]⟩

theorem cube_solve (he : ε ≤ 1/20)
    (h : ∀ x : Vec, (∀ i, |x i| ≤ 1) → ∀ i, |F x i - x i| ≤ ε) :
    ∃ x : Vec, F x = 0 ∧ (∀ y, F y = 0 → y = x) ∧
      ∀ i, |x i| ≤ 5*ε/3 ∧ |x i| ≤ 1/12 ∧ -1 < x i ∧ x i < 1 :=
  (Near.of_cube h).interior_zero he

theorem family_solve {Θ : Type*} (G : Θ → Vec →ᵃ[ℝ] Vec)
    (he : ε ≤ 1/20) (h : ∀ θ, Near (G θ) ε) :
    ∃ X : Θ → Vec, ∀ θ, G θ (X θ) = 0 ∧ (∀ y, G θ y = 0 → y = X θ) ∧
      ∀ i, |X θ i| ≤ 5*ε/3 ∧ |X θ i| ≤ 1/12 ∧ -1 < X θ i ∧ X θ i < 1 :=
  Classical.axiomOfChoice (fun θ => (h θ).interior_zero he)

theorem uniform_small {Θ : ℝ → Type*} (G : (r : ℝ) → Θ r → Vec →ᵃ[ℝ] Vec)
    (h : ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r, 0 < r → r < r₀ → ∀ θ, Near (G r θ) δ) :
    ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∀ θ, ∃ x, G r θ x = 0 ∧ (∀ y, G r θ y = 0 → y = x) ∧ ∀ i, |x i| < η := by
  intro η hη
  let δ := min (1/20) (η/2)
  have small : δ ≤ 1/20 := min_le_left _ _
  have fit : δ ≤ η/2 := min_le_right _ _
  obtain ⟨r₀,h₀,H⟩ := h δ (by unfold δ; positivity)
  refine ⟨r₀,h₀,fun r hr hr' θ => ?_⟩
  obtain ⟨x,hx,u,b⟩ := (H r hr hr' θ).interior_zero small
  exact ⟨x,hx,u,fun i => by linarith only [(b i).1,fit,hη]⟩

#print axioms Near.inverse
#print axioms Near.solve
#print axioms Near.interior_zero
#print axioms cube_solve
#print axioms family_solve
#print axioms uniform_small

end SaddleMount.DividerSolve
