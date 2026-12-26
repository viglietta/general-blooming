import SolverWalkProduct
import SolverLast

namespace Bridge.Workspace.Walk
open Complexity

def pick (A : ℕ → ℕ → ℤ) (n k : ℕ) : ℕ :=
  lastNZ (fun j => ∑ i ∈ Finset.range n, (A i j)^2) (k-1)

theorem pick_lt (A : ℕ → ℕ → ℤ) (n k : ℕ) (hk : 0 < k) : pick A n k < k :=
  (lastNZ_le _ _).trans_lt (by omega)

theorem column_zero (A : ℕ → ℕ → ℤ) (n j : ℕ) :
    (∑ i ∈ Finset.range n, (A i j)^2) = 0 ↔ ∀ i < n, A i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i j))]
  simp only [Finset.mem_range,sq_eq_zero_iff]

theorem pick_nonzero (A : ℕ → ℕ → ℤ) (n k : ℕ)
    (h : ∃ i < n, ∃ j < k, A i j ≠ 0) : ∃ i < n, A i (pick A n k) ≠ 0 := by
  obtain ⟨i,hi,j,hj,ne⟩ := h
  have e := lastNZ_exists (fun t => ∑ r ∈ Finset.range n, (A r t)^2) (k-1)
    ⟨j,by omega,fun z => ne ((column_zero A n j).mp z i hi)⟩
  by_contra! zero
  exact e ((column_zero A n (pick A n k)).mpr zero)

theorem pick_high (A : ℕ → ℕ → ℤ) (n k i j : ℕ) (hi : i < n) (hj : j < k)
    (h : pick A n k < j) : A i j = 0 :=
  (column_zero A n j).mp (lastNZ_high _ _ _ h (by omega)) i hi

theorem Entries.pick_column {X : Type} {s : X → Word} {A : X → ℕ → ℕ → ℤ}
    {n k : X → ℕ} (ha : Entries s A) (hn : Short s n) (hk : Short s k) :
    Short s (fun x => pick (A x) (n x) (k x)) := by
  have cols : IntFamily s (fun x j => ∑ i ∈ Finset.range (n x), (A x i j)^2) := by
    intro Y u x j ctx hj
    apply IntFamily.sum (f := fun y i => (A (x y) i (j y))^2) _ (hn.lift x ctx)
    intro Z t y i hy hi
    have entry := ha (x ∘ y) (ctx.lift y hy) hi (hj.lift y hy)
    exact (entry.mul entry).change fun _ => (sq _).symm
  exact cols.last (hk.sub (Short.const s 1))

#print axioms pick_lt
#print axioms pick_nonzero
#print axioms pick_high
#print axioms Entries.pick_column
end Bridge.Workspace.Walk
