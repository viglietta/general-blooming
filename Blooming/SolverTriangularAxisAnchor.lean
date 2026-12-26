import SolverTriangularAxisMenu
import SolverTriangularAxisLimit

namespace Bridge.Workspace.Triangular.LocalAxis
open Filter Topology Set
noncomputable section

variable {i k M N : ℕ} {c : Polar.Table}

theorem root {lt : k < i} {z : Fin i → ℝ} {y : ℝ} {r : ℕ} (hr : r ≤ M)
    (h : ∃ t, endpoint M N (axis M N c (early lt z)) r (z ⟨k,lt⟩) t ≠ 0)
    (e : endpoint M N (axis M N c (early lt z)) r (z ⟨k,lt⟩) y = 0) :
    (menu lt M N c).Root z y := by
  let A := top M N c (early lt z)
  have hA : A < M+1 := Nat.lt_succ_of_le (top_le _ _ _ _)
  let w := A+r*(M+1)
  have l : w%(M+1) = A := by
    rw [show w = A+r*(M+1) from rfl,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hA]
  have d : w/(M+1) = r := by
    rw [show w = A+r*(M+1) from rfl,Nat.add_mul_div_right _ _ (Nat.succ_pos _),
      Nat.div_eq_of_lt hA,zero_add]
  refine ⟨w,(Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mp (d.trans_lt (Nat.lt_succ_of_le hr)),?_⟩
  simp only [menu,l,d]
  exact ⟨h,e⟩

theorem limit_root {lt : k < i} {z : Fin i → ℝ} {y : ℝ}
    {Y : Type} {F : Filter Y} [F.NeBot] {t u : Y → ℝ}
    (live : Live M N (axis M N c (early lt z)))
    (ht : Tendsto t F (𝓝 (z ⟨k,lt⟩))) (hu : Tendsto u F (𝓝 y))
    (ne : ∀ᶠ j in F, t j ≠ z ⟨k,lt⟩)
    (h : ∀ᶠ j in F, Extremum.twoValue N M (axis M N c (early lt z)) (t j) (u j) = 0) :
    (menu lt M N c).Root z y := by
  obtain ⟨_,hr,yes,e⟩ := limit live ht hu ne h
  exact root hr yes e

theorem anchor {lt : k < i} {z : Fin i → ℝ} {y : ℝ} {I : Set ℝ} {u : ℝ → ℝ}
    (live : Live M N (axis M N c (early lt z)))
    (out : z ⟨k,lt⟩ ∉ I) (lim : z ⟨k,lt⟩ ∈ closure I)
    (hu : Tendsto u (𝓝[I] (z ⟨k,lt⟩)) (𝓝 y))
    (h : ∀ t ∈ I, Extremum.twoValue N M (axis M N c (early lt z)) t (u t) = 0) :
    (menu lt M N c).Root z y := by
  obtain ⟨_,hr,yes,e⟩ := one_sided live out lim hu h
  exact root hr yes e

#print axioms anchor
end
end Bridge.Workspace.Triangular.LocalAxis
