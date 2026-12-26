import Thick

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

abbrev Plane := ℝ × ℝ

def xy (s : Side) (v : Plane) : Plane := match s with
  | .left => v
  | .right => (v.2,v.1)

def spare (T : ℝ) : Set Plane :=
  {v | v.1 + v.2 = -17*T/10 ∧ -9*T/10 ≤ v.1 ∧ v.1 ≤ -8*T/10}

def segment (i : Pin E V) : Set Plane :=
  {v | ((side i).mount (sc E V)).onHinge (ix i) (xy (side i) v)}

def root (E V : Type) [Fintype E] [Fintype V] : Set Plane :=
  convexHull ℝ (spare (1/(rho E V)^40) ∪ ⋃ i : Pin E V, segment i)

theorem mark_spare {v : Plane} (i : Pin E V) (h : v ∈ spare (1/(rho E V)^40)) :
    (xy (side i) v).1 < ((side i).mount (sc E V)).F (ix i) (xy (side i) v).2 := by
  let s := sc E V
  let T := 1/(rho E V)^40
  have ht : 0 < T := by have := (tiny E V).pos; unfold T; positivity
  obtain ⟨hi,hin⟩ := range i
  have hA := (side i).plate s hi hin
  have hI : 0 < ((side i).mount s).I (ix i) :=
    (intercept_bound s (by exact_mod_cast hi : (1:ℝ) ≤ ix i) hin ((side i).base_bound s)).1
  have small : ((side i).mount s).A (ix i) ≤ 1/10 := by linarith [hA.A₁,s.tiny]
  have b : (xy (side i) v).1 ≤ -8*T/10 ∧ -T ≤ (xy (side i) v).2 := by
    change v.1 + v.2 = -17*T/10 ∧ -9*T/10 ≤ v.1 ∧ v.1 ≤ -8*T/10 at h
    cases side i <;> simp only [xy] <;> constructor <;> linarith
  unfold Chain.F line
  linarith [mul_le_mul_of_nonneg_left b.2 hA.A₀,mul_le_mul_of_nonneg_right small ht.le]

theorem mark_other {v : Plane} {i j : Pin E V} (ne : i ≠ j) (h : v ∈ segment j) :
    (xy (side i) v).1 < ((side i).mount (sc E V)).F (ix i) (xy (side i) v).2 := by
  let s := sc E V
  obtain ⟨hi,hin⟩ := range i
  obtain ⟨hj,hjn⟩ := range j
  change ((side j).mount s).onHinge (ix j) (xy (side j) v) at h
  by_cases same : side i = side j
  · rw [← same] at h
    have e := ((side i).mount s).unique_min hj hi
      (fun e => ne (same_ix same e.symm)) hjn hin h.2
    have u : 0 < margin (1/rho E V) := by
      have := (tiny E V).pos
      unfold margin
      positivity
    rw [h.1]
    linarith
  · have reflxy : xy (side i) v = ((xy (side j) v).2,(xy (side j) v).1) := by
      cases e : side i <;> cases f : side j <;> simp [e,f,xy] at same ⊢
    have hI : 0 < ((side i).mount s).I (ix i) :=
      (intercept_bound s (by exact_mod_cast hi : (1:ℝ) ≤ ix i) hin ((side i).base_bound s)).1
    have hA := (side i).plate s hi hin
    have ⟨a,b⟩ := (side j).hinge_range s hj hjn h.2
    rw [reflxy]
    exact ((side i).mount s).opposite hI.le hA.A₀ (by linarith [s.tiny,hA.A₁])
      (nlarge s) s.tall a (by rw [h.1]; exact b)

theorem root_exposed (i : Pin E V) :
    let s := (side i).mount (sc E V)
    (∀ v ∈ root E V, (xy (side i) v).1 ≤ s.F (ix i) (xy (side i) v).2) ∧
      {v ∈ root E V | (xy (side i) v).1 = s.F (ix i) (xy (side i) v).2} = segment i := by
  intro s
  have incl : root E V ⊆ {v | xy (side i) v ∈ s.side (ix i)} := by
    apply convexHull_min
    · rintro v (hv|hv)
      · exact .inl (mark_spare i hv)
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
      by_cases h : i = j
      · subst j; exact .inr hj
      · exact .inl (mark_other h hj)
    · intro x hx y hy a b ha hb e
      have h := s.side_convex (ix i) hx hy ha hb e
      change xy (side i) _ ∈ s.side (ix i)
      cases eq : side i <;> rw [eq] at h <;> exact h
  constructor
  · intro v hv
    exact (incl hv).elim (fun h => h.le) (fun h => h.1.le)
  ext v
  exact ⟨fun h => (incl h.1).resolve_left h.2.not_lt,
    fun h => ⟨subset_convexHull ℝ _ (.inr (Set.mem_iUnion.mpr ⟨i,h⟩)),h.1⟩⟩

end
end FreeNet
