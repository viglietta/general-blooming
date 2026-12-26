import SolverCritical
import SolverMinima
import SolverRootBound

namespace FiniteDrawing.FiniteZero
open Set

theorem compact_bound {ι A : Type} [Fintype ι] [Fintype A] {d : ℕ}
    {F : (ι → ℝ) → ℝ} (hf : Degree d F) (cf : Continuous F)
    (pos : ∀ x, 0 ≤ F x) (comp : IsCompact {x | F x = 0})
    (x : A → {x | F x = 0}) (sep : ∀ i j, i ≠ j → x j ∉ connectedComponent (x i)) :
    Fintype.card A ≤ (2*d+1)^Fintype.card ι := by
  have cb : Continuous (fun z : ι → ℝ => ∑ i, z i ^ (2*d+2)) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow _)
  obtain ⟨ε,hε,y,inj,hmin⟩ := minima cf cb pos comp x sep
  obtain ⟨f,hdeg,hcrit⟩ := critical hf hε
  exact root_bound (2*d) f hdeg y inj (fun a => hcrit (y a) (hmin a))

variable {ι : Type} [Fintype ι] {d : ℕ} {F : (ι → ℝ) → ℝ}
  (hf : Degree d F) (cf : Continuous F)
  (pos : ∀ x, 0 ≤ F x) (comp : IsCompact {x | F x = 0})
include hf cf pos comp

theorem compact_components :
    let K := {x | F x = 0}
    let U := Set.range (connectedComponent : K → Set K)
    U.Finite ∧ U.ncard ≤ (2*d+1)^Fintype.card ι := by
  classical
  intro K U
  let N := (2*d+1)^Fintype.card ι
  have exists_rep (u : U) : ∃ x : K, connectedComponent x = u.val := u.property
  choose r hr using exists_rep
  have bound {A : Type} [Fintype A] (g : A → U) (inj : Function.Injective g) :
      Fintype.card A ≤ N := by
    apply compact_bound hf cf pos comp (fun i => r (g i))
    intro i j ne h
    have q := connectedComponent_eq h
    rw [hr,hr] at q
    exact ne (inj (Subtype.ext q))
  have fin : U.Finite := by
    by_contra h
    let g := Set.Infinite.natEmbedding U h
    have b := bound (fun i : Fin (N+1) => g i.val)
      (fun _ _ e => Fin.ext (g.injective e))
    rw [Fintype.card_fin] at b
    exact Nat.not_succ_le_self N b
  let := fin.fintype
  exact ⟨fin,by rw [← Set.fintypeCard_eq_ncard]; exact bound id Function.injective_id⟩

theorem compact_cover_bound :
    ∃ T : Set (Set (ι → ℝ)), T.Finite ∧ T.ncard ≤ (2*d+1)^Fintype.card ι ∧
      (∀ C ∈ T, C ⊆ {x | F x = 0} ∧ IsCompact C ∧ IsPreconnected C) ∧
      ∀ y, F y = 0 → ∃ C ∈ T, y ∈ C := by
  let K := {x | F x = 0}
  let : CompactSpace K := isCompact_iff_compactSpace.mp comp
  let U := Set.range (connectedComponent : K → Set K)
  let proj (C : Set K) := Subtype.val '' C
  obtain ⟨fin,b⟩ := compact_components hf cf pos comp
  refine ⟨proj '' U,fin.image _,(Set.ncard_image_le fin).trans b,?_,?_⟩
  · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    refine ⟨?_,isClosed_connectedComponent.isCompact.image continuous_subtypeVal,
      isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  · intro y hy
    let z : K := ⟨y,hy⟩
    exact ⟨proj (connectedComponent z),⟨_,⟨z,rfl⟩,rfl⟩,z,mem_connectedComponent,rfl⟩

theorem compact_cover :
    ∃ T : Set (Set (ι → ℝ)), T.Finite ∧
      (∀ C ∈ T, C ⊆ {x | F x = 0} ∧ IsCompact C ∧ IsPreconnected C) ∧
      ∀ y, F y = 0 → ∃ C ∈ T, y ∈ C := by
  obtain ⟨T,fin,_,sub,cov⟩ := compact_cover_bound hf cf pos comp
  exact ⟨T,fin,sub,cov⟩

#print axioms compact_bound
#print axioms compact_components
#print axioms compact_cover_bound
#print axioms compact_cover
end FiniteDrawing.FiniteZero
