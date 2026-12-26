import SolverWingLaminar

namespace TriangleTree.Balance.Zigzag
open Finset
noncomputable section
variable {n : ℕ}

abbrev Cut (n : ℕ) := Fin (n-1)

def start (j : Cut n) := (j.val+1)/2
def stop (j : Cut n) := n-j.val/2
def tip (j : Cut n) := if j.val % 2 = 0 then start j + 1 else stop j - 1

theorem order (j : Cut n) : start j < tip j ∧ tip j < stop j ∧ stop j ≤ n := by
  have h := j.isLt
  unfold tip start stop
  split <;> omega

def block (n a b : ℕ) := (univ : Finset (Fin n)).filter fun i => a ≤ i.val ∧ i.val < b
theorem inside {a b : ℕ} {i : Fin n} : i ∈ block n a b ↔ a ≤ i.val ∧ i.val < b :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem present {a b : ℕ} (lt : a < b) (le : b ≤ n) : (block n a b).Nonempty :=
  ⟨⟨a,lt.trans_le le⟩,inside.mpr ⟨le_rfl,lt⟩⟩

def whole (j : Cut n) := block n (start j) (stop j)
def left (j : Cut n) := block n (start j) (tip j)
def right (j : Cut n) := block n (tip j) (stop j)

theorem children (j : Cut n) : whole j = left j ∪ right j := by
  ext i
  simp only [whole,left,right,mem_union,inside]
  have := order j
  omega

theorem later {j k : Cut n} (lt : j < k) :
    whole k ⊆ left j ∨ whole k ⊆ right j := by
  have l : j.val < k.val := lt
  by_cases e : j.val % 2 = 0
  · right
    intro i h
    have a := inside.mp h
    apply inside.mpr
    simp only [tip,e,ite_true,start,stop] at a ⊢
    omega
  · left
    intro i h
    have a := inside.mp h
    apply inside.mpr
    simp only [tip,ite_eq_right e,start,stop] at a ⊢
    omega

theorem separate {j k : Cut n} (lt : j < k) : whole j ≠ whole k := by
  intro eq
  obtain ⟨a,b,c⟩ := order j
  rcases later lt with sub|sub
  · have x : (⟨tip j,b.trans_le c⟩ : Fin n) ∈ whole k := by
      rw [← eq]
      exact inside.mpr ⟨a.le,b⟩
    exact lt_irrefl _ (inside.mp (sub x)).2
  · have x : (⟨start j,a.trans (b.trans_le c)⟩ : Fin n) ∈ whole k := by
      rw [← eq]
      exact inside.mpr ⟨le_rfl,a.trans b⟩
    exact a.not_ge (inside.mp (sub x)).1

#print axioms separate
end
end TriangleTree.Balance.Zigzag
