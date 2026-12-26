import SolverTriangularBox

namespace Bridge.Workspace.Triangular.BoxCut
open Finset Extremum
open BoxBoundary (region familyRegion)
open FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Thom FiniteDrawing.FiniteZero.Sweep
noncomputable section

variable {n k L M D : ℕ} {p c : ℕ → ℝ} {P h : (Fin n → ℝ) → ℝ} {I : Set ℝ}

theorem least (ne : ∃ j < (M+1)^(n+3), c j ≠ 0) :
    ∃ u < (M+1)^(n+1), ∃ b ≤ M, (∃ i ≤ M, cubeAt n M c u b i ≠ 0) ∧
      ∀ e < b, ∀ i ≤ M, cubeAt n M c u e i = 0 := by
  classical
  obtain ⟨j,hj,nz⟩ := ne
  obtain ⟨l,hl,i,hi,rfl⟩ := split_digit hj
  obtain ⟨u,hu,b,hb,rfl⟩ := split_digit hl
  let S := (range (M+1)).filter (fun e => ∃ t ≤ M, cubeAt n M c u e t ≠ 0)
  have mem (e : ℕ) : e ∈ S ↔ e ≤ M ∧ ∃ t ≤ M, cubeAt n M c u e t ≠ 0 := by simp [S]
  obtain ⟨v,hv,first⟩ := exists_min_image S id ⟨b,(mem b).mpr ⟨hb,i,hi,nz⟩⟩
  obtain ⟨le,yes⟩ := (mem v).mp hv
  refine ⟨u,hu,v,le,yes,?_⟩
  intro e he t ht
  by_contra bad
  exact he.not_ge (first e ((mem e).mpr ⟨he.le.trans le,t,ht,bad⟩))

theorem regular (hp : Degree D P)
    (comp : IsCompact {x | P x = 0}) (cont : ContinuousOn h {x | P x = 0})
    (a : Valid (region {x | P x = 0} h) L p)
    (b : Valid (familyRegion (pairSet {x | P x = 0} h) (pairedCost n)) M c)
    (op : IsOpen I)
    (clear : ∀ t ∈ I, ¬ Bad (n+1) L p t ∧ ¬ Bad (n+n+2) M c t) :
    Regular {x | P x = 0} h I := by
  obtain ⟨j,hj,nz⟩ := a.1
  obtain ⟨l,hl,i,hi,rfl⟩ := split_digit hj
  obtain ⟨u,hu,e,he,yes,low⟩ := least b.1
  apply regular_rows hp comp cont (law a) (fun t => (family_law b t).low) hl hu he low op
  intro t ht
  have lt : e*(M+1)^(n+n+1)+u < (M+1)^(n+n+2) := by
    rw [pow_succ' (M+1) (n+n+1)]
    exact (Nat.add_lt_add_left hu _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ he))
  exact ⟨fun z => (clear t ht).1 ⟨l,hl,live ⟨i,hi,nz⟩,z⟩,
    fun z => (clear t ht).2 ⟨_,lt,live yes,z⟩⟩

theorem regular_projected {p c : Polar.Table} {A B : ℕ}
    {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}
    (first : Projected (n+2) k L A p (fun z => region {x | F z x = 0} h))
    (both : Projected (n+n+3) k M B c
      (fun z => familyRegion (pairSet {x | F z x = 0} h) (pairedCost n))) (z : Fin k → ℝ)
    (hf : Degree D (F z)) (comp : IsCompact {x | F z x = 0})
    (cont : ContinuousOn h {x | F z x = 0}) (op : IsOpen I)
    (clear : ∀ t ∈ I, ¬ Cut (n+1) L A p z t ∧ ¬ Cut (n+n+2) M B c z t) :
    Regular {x | F z x = 0} h I := by
  obtain ⟨i,hi,j,hj,u⟩ := first z
  obtain ⟨e,he,v,hv,w⟩ := both z
  exact regular hf comp cont u w op (fun t ht =>
    ⟨fun b => (clear t ht).1 ⟨i,hi,j,hj,b⟩,fun b => (clear t ht).2 ⟨e,he,v,hv,b⟩⟩)

#print axioms regular_projected
end
end Bridge.Workspace.Triangular.BoxCut
