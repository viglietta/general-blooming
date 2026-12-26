import DividerMotionTower

noncomputable section
namespace SaddleShell.DividerMotion.Tower
open Set
open scoped Classical
variable {ι : Type} [Fintype ι] {R : Blueprint ι} (A : Tower R)
  {x : ℝ} {P : Point} {i j : ι}

def roof (x : ℝ) := Finset.univ.sup' ⟨R.hub,Finset.mem_univ _⟩
  (fun i => (A.span i).top x)

theorem at_most (i : ι) (x : ℝ) : (A.span i).top x ≤ A.roof x :=
  Finset.le_sup' (fun i => (A.span i).top x) (Finset.mem_univ i)

theorem positive (x : ℝ) : 0 < A.roof x ↔ x ∈ Ioo (1/4:ℝ) (3/4) := by
  constructor
  · intro hp
    obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup'
      (show (Finset.univ : Finset ι).Nonempty from ⟨R.hub,Finset.mem_univ _⟩)
      (fun i => (A.span i).top x)
    have h : ∀ i, 0 < (A.span i).top x → x ∈ Ioo (1/4:ℝ) (3/4) := by
      refine R.ascend (p := fun i => 0 < (A.span i).top x → x ∈ Ioo (1/4:ℝ) (3/4)) ?_ ?_
      · rw [← A.root_base x,(A.span R.hub).gap,A.hub]
        exact id
      intro u v e ih h
      by_cases hv : x ∈ (A.span v).interior
      · exact ih ((A.nonneg _ _).trans_lt
          (((A.span u).gap _).mpr (A.nested _ _ e (Ioo_subset_Icc_self hv))))
      rw [(A.span _).zero hv,A.rise _ _ e] at h
      exact ih h
    exact h j (he ▸ hp)
  · intro hx
    have h : x ∈ (A.span R.hub).interior := by rw [A.hub]; exact hx
    exact ((A.nonneg _ _).trans_lt (((A.span _).gap _).mpr h)).trans_le (A.at_most _ _)

def cap : Cap where
  h := A.roof
  cont := Continuous.finset_sup'_apply (f := fun i => (A.span i).top)
    ⟨R.hub,Finset.mem_univ _⟩ (fun i _ => (A.span i).continuous)
  nonneg x := (A.nonneg R.hub x).trans (((A.span _).below x).trans (A.at_most _ _))
  pos := A.positive

theorem attains (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
    ∃ i, x ∈ (A.span i).band ∧ A.cap.h x = (A.span i).top x := by
  obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset ι).Nonempty from ⟨R.hub,Finset.mem_univ _⟩)
    (fun i => (A.span i).top x)
  have h : ∀ j, ∃ i, x ∈ (A.span i).band ∧ (A.span j).top x = (A.span i).top x := by
    refine R.ascend (p := fun j => ∃ i, x ∈ (A.span i).band ∧ (A.span j).top x = (A.span i).top x) ?_ ?_
    · exact ⟨R.hub,by rw [A.hub]; exact hx,rfl⟩
    intro u v e ih
    by_cases hv : x ∈ (A.span v).band
    · exact ⟨v,hv,rfl⟩
    rw [(A.span _).zero (fun f => hv (Ioo_subset_Icc_self f)),A.rise _ _ e]
    exact ih
  obtain ⟨i,hi,eq⟩ := h j
  exact ⟨i,hi,he.trans eq⟩

theorem visible (hi : x ∈ (A.span i).band) :
    A.cap.h x = (A.span i).top x ↔
      ∀ j, R.edge i j → x ∉ (A.span j).interior := by
  constructor
  · intro eq j e hx
    have h : (A.span j).top x ≤ A.cap.h x := A.at_most j x
    rw [eq,← A.rise _ _ e] at h
    exact h.not_gt (((A.span j).gap x).mpr hx)
  intro he
  obtain ⟨j,hj,h⟩ := A.attains (A.inside i hi)
  apply le_antisymm _ (A.at_most i x)
  change A.cap.h x ≤ _
  rw [h]
  rcases lt_trichotomy (R.rank i) (R.rank j) with a|a|a
  · obtain ⟨k,e,hx,_,h'⟩ := (A.chain hi hj a).2.2
    obtain rfl := h'.resolve_right (he _ e)
    rw [(A.span _).zero (he _ e),A.rise _ _ e]
  · rw [A.unique hi hj a]
  exact (A.chain hj hi a).1.trans ((A.span i).below x)

theorem part (i : ι) : (A.span i).block ⊆ A.cap.body :=
  fun _ h => ⟨A.inside i h.1,⟨(A.nonneg _ _).trans h.2.1.1,
    h.2.1.2.trans (A.at_most i _)⟩,h.2.2⟩

theorem cover : A.cap.body = ⋃ i, (A.span i).block := by
  apply Subset.antisymm _ (iUnion_subset A.part)
  intro P hp
  obtain ⟨i,hi,eq⟩ := A.attains hp.1
  apply mem_iUnion.mpr
  have h : ∀ j, P.1 ∈ (A.span j).band → P.2.1 ≤ (A.span j).top P.1 →
      ∃ k, P ∈ (A.span k).block := by
    refine R.ascend (p := fun j => P.1 ∈ (A.span j).band → P.2.1 ≤ (A.span j).top P.1 → ∃ k, P ∈ (A.span k).block) ?_ ?_
    · exact fun h1 h2 => ⟨R.hub,h1,⟨by rw [A.root_base]; exact hp.2.1.1,h2⟩,hp.2.2⟩
    intro u v e ih h1 h2
    rcases le_total ((A.span v).base P.1) P.2.1 with h|h
    · exact ⟨v,h1,⟨h,h2⟩,hp.2.2⟩
    rw [A.rise _ _ e] at h
    exact ih (Ioo_subset_Icc_self (A.nested _ _ e h1)) h
  exact h i hi (hp.2.1.2.trans eq.le)

theorem exposed (h : P ∈ (A.span i).block) :
    P ∈ A.cap.skin ↔
      P.2.2 = 0 ∨ P.2.2 = 1 ∨
      (P.2.1 = (A.span i).base P.1 ∧ i = R.hub) ∨
      (P.2.1 = (A.span i).top P.1 ∧
        ∀ j, R.edge i j → P.1 ∉ (A.span j).interior) := by
  have l : P.2.1 = 0 ↔ P.2.1 = (A.span i).base P.1 ∧ i = R.hub := by
    rw [← A.ground h.1]
    exact ⟨fun eq => by constructor <;> linarith [h.2.1.1,A.nonneg i P.1],
      fun a => a.1.trans a.2⟩
  have r : P.2.1 = A.cap.h P.1 ↔ P.2.1 = (A.span i).top P.1 ∧
        ∀ j, R.edge i j → P.1 ∉ (A.span j).interior := by
    rw [← A.visible h.1]
    have hi : (A.span i).top P.1 ≤ A.cap.h P.1 := A.at_most i _
    exact ⟨fun eq => by constructor <;> linarith [h.2.1.2],fun a => a.1.trans a.2.symm⟩
  rw [Cap.skin,mem_ofPred_eq,and_iff_right (A.part i h),l,r]
  tauto

#print axioms cover
#print axioms exposed
end SaddleShell.DividerMotion.Tower
