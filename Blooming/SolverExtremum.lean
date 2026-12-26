import SolverExtremumBox
import SolverExtremumPolynomial

namespace Bridge.Workspace.Extremum
open Filter Topology Set Metric
noncomputable section

open FiniteDrawing.FiniteZero.Thom

abbrev Rows := ℕ → ℕ → ℝ

def equation (k M N : ℕ) (c : Rows) (T : ℕ → ℝ) (v : ℝ) :=
  expand (k+1) M (fun u => value N (c u) v) T

def Nonzero (k M N : ℕ) (c : Rows) : Prop :=
  ∃ u < (M+1)^(k+1), ∃ b ≤ N, c u b ≠ 0

variable {k M N : ℕ} {K : Set (Fin k → ℝ)} {h : (Fin k → ℝ) → ℝ}
    {c : Rows} {R : ℝ → ℝ → Prop}

def Uniform (K : Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ)
    (M N : ℕ) (c : Rows) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ T : ℕ → ℝ, 0 < T 0 → ∀ x ∈ box K T,
    (∀ y ∈ box K T, R (h x) (h y)) → equation k M N c T (h x) = 0

theorem uniform_of_one (anti : ∀ a b : ℝ, R a b → R b a → a = b)
    (one : ∀ T : ℕ → ℝ, 0 < T 0 → (box K T).Nonempty →
      ∃ x ∈ box K T, (∀ y ∈ box K T, R (h x) (h y)) ∧ equation k M N c T (h x) = 0) :
    Uniform K h M N c R := by
  intro T pos x hx hxopt
  obtain ⟨z,hz,hzopt,eq⟩ := one T pos ⟨x,hx⟩
  rw [anti _ _ (hxopt z hz) (hzopt x hx)]
  exact eq

theorem local_coeff (law : Uniform K h M N c R) {x : Fin k → ℝ} (hx : x ∈ K)
    (best : ∀ᶠ y in 𝓝[K] x, R (h x) (h y)) :
    ∀ u < (M+1)^(k+1), value N (c u) (h x) = 0 := by
  obtain ⟨A,hA⟩ := stable_box hx best
  apply open_zero (k+1) M _ A
  filter_upwards [hA] with T ok
  exact law T ok.1 x ok.2.1 ok.2.2

structure Both (K : Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ)
    (M N : ℕ) (c : Rows) : Prop where
  low : Uniform K h M N c (· ≤ ·)
  high : Uniform K h M N c (· ≥ ·)

theorem Both.local_equation (law : Both K h M N c) {x : Fin k → ℝ} (hx : x ∈ K)
    (best : (∀ᶠ y in 𝓝[K] x, h x ≤ h y) ∨ (∀ᶠ y in 𝓝[K] x, h y ≤ h x)) :
    ∀ u < (M+1)^(k+1), value N (c u) (h x) = 0 := by
  rcases best with lo|hi
  · exact local_coeff law.low hx lo
  · exact local_coeff law.high hx hi

theorem Both.no_extrema (law : Both K h M N c) (I : Set ℝ)
    (clear : ∀ v ∈ I, ∃ u < (M+1)^(k+1), value N (c u) v ≠ 0) :
    ∀ x ∈ K, h x ∈ I → ¬(∀ᶠ y in 𝓝[K] x, h x ≤ h y) ∧ ¬(∀ᶠ y in 𝓝[K] x, h y ≤ h x) := by
  intro x hx hv
  obtain ⟨u,hu,ne⟩ := clear (h x) hv
  exact ⟨fun lo => ne (law.local_equation hx (.inl lo) u hu),
    fun hi => ne (law.local_equation hx (.inr hi) u hu)⟩

theorem Both.finite_cuts (law : Both K h M N c) (nz : Nonzero k M N c) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ N ∧
      ∀ x ∈ K, h x ∉ E → ¬(∀ᶠ y in 𝓝[K] x, h x ≤ h y) ∧ ¬(∀ᶠ y in 𝓝[K] x, h y ≤ h x) := by
  obtain ⟨u,hu,ne⟩ := nz
  have b := root_count (d:=N) (f:=c u) ne
  exact ⟨_,b.1,b.2,law.no_extrema {v | value N (c u) v = 0}ᶜ (fun _ hv => ⟨u,hu,hv⟩)⟩

theorem Both.eliminate (law : Both K h M N c) (nz : Nonzero k M N c) :
    ∃ g : ℕ → ℝ, (∃ b ≤ N, g b ≠ 0) ∧ ∀ x ∈ K,
      ((∀ᶠ y in 𝓝[K] x, h x ≤ h y) ∨ (∀ᶠ y in 𝓝[K] x, h y ≤ h x)) → value N g (h x) = 0 := by
  obtain ⟨u,hu,ne⟩ := nz
  exact ⟨c u,ne,fun _ hx best => law.local_equation hx best u hu⟩

#print axioms local_coeff
#print axioms Both.no_extrema
#print axioms Both.finite_cuts
#print axioms Both.eliminate

end
end Bridge.Workspace.Extremum
