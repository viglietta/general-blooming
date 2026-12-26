import SolverExtremum

namespace Bridge.Workspace.Extremum
open Filter Topology Set Metric
noncomputable section

open FiniteDrawing.FiniteZero.Thom

variable {k M N d : ℕ}

theorem eliminate_family {A : Type} {K : A → Set (Fin k → ℝ)}
    {h : A → (Fin k → ℝ) → ℝ} {c : A → Rows}
    (law : ∀ t, Both (K t) (h t) M N (c t)) (ne : ∃ t, Nonzero k M N (c t)) :
    ∃ u < (M+1)^(k+1), (∃ t, ∃ b ≤ N, c t u b ≠ 0) ∧
      ∀ t, ∀ x ∈ K t, ((∀ᶠ y in 𝓝[K t] x, h t x ≤ h t y) ∨
        (∀ᶠ y in 𝓝[K t] x, h t y ≤ h t x)) → value N (c t u) (h t x) = 0 := by
  obtain ⟨t,u,hu,nz⟩ := ne
  exact ⟨u,hu,⟨t,nz⟩,fun t _ hx best => (law t).local_equation hx best u hu⟩

def atParameter (d : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (t : ℝ) : Rows :=
  fun u b => value d (a u b) t

def twoValue (N d : ℕ) (g : ℕ → ℕ → ℝ) (t v : ℝ) :=
  value N (fun b => value d (g b) t) v

variable {K : ℝ → Set (Fin k → ℝ)} {h : ℝ → (Fin k → ℝ) → ℝ}
    {a : ℕ → ℕ → ℕ → ℝ}

theorem eliminate_parameter
    (law : ∀ t, Both (K t) (h t) M N (atParameter d a t))
    (nz : ∃ u < (M+1)^(k+1), ∃ b ≤ N, ∃ i ≤ d, a u b i ≠ 0) :
    ∃ g : ℕ → ℕ → ℝ, (∃ b ≤ N, ∃ i ≤ d, g b i ≠ 0) ∧
      (∀ t, ∀ x ∈ K t, ((∀ᶠ y in 𝓝[K t] x, h t x ≤ h t y) ∨
        (∀ᶠ y in 𝓝[K t] x, h t y ≤ h t x)) → twoValue N d g t (h t x) = 0) ∧
      ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ d ∧ ∀ t ∉ E,
        (∃ b ≤ N, value d (g b) t ≠ 0) ∧ {v | twoValue N d g t v = 0}.Finite ∧
          {v | twoValue N d g t v = 0}.ncard ≤ N := by
  obtain ⟨u,hu,b,hb,ne⟩ := nz
  have exc := root_count (d:=d) (f:=a u b) ne
  refine ⟨a u,⟨b,hb,ne⟩,fun t _ hx best => (law t).local_equation hx best u hu,
    _,exc.1,exc.2,?_⟩
  intro t ht
  have live : ∃ j ≤ N, value d (a u j) t ≠ 0 := ⟨b,hb,ht⟩
  exact ⟨live,root_count (f:=fun j => value d (a u j) t) live⟩

theorem fiber_cuts
    (law : ∀ t, Both (K t) (h t) M N (atParameter d a t))
    (nz : ∃ u < (M+1)^(k+1), ∃ b ≤ N, ∃ i ≤ d, a u b i ≠ 0) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ d ∧ ∀ t ∉ E,
      ∃ F : Set ℝ, F.Finite ∧ F.ncard ≤ N ∧
        ∀ x ∈ K t, h t x ∉ F → ¬(∀ᶠ y in 𝓝[K t] x, h t x ≤ h t y) ∧
          ¬(∀ᶠ y in 𝓝[K t] x, h t y ≤ h t x) := by
  obtain ⟨g,_,ok,E,fin,card,good⟩ := eliminate_parameter law nz
  refine ⟨E,fin,card,fun t ht => ?_⟩
  obtain ⟨_,f,c⟩ := good t ht
  exact ⟨_,f,c,fun x hx hne =>
    ⟨fun lo => hne (ok t x hx (.inl lo)),fun hi => hne (ok t x hx (.inr hi))⟩⟩

#print axioms eliminate_family
#print axioms eliminate_parameter
#print axioms fiber_cuts

end
end Bridge.Workspace.Extremum
