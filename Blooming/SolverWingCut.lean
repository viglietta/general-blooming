import SolverWingZigzag

namespace TriangleTree.Balance.Zigzag
open Finset
noncomputable section
variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)

def pull (t : Finset (Fin n)) := t.image e.symm

theorem mem {i : X} {t : Finset (Fin n)} : i ∈ pull e t ↔ e i ∈ t := by
  constructor
  · intro a
    obtain ⟨j,h,rfl⟩ := mem_image.mp a
    simpa using h
  · exact fun h => mem_image.mpr ⟨_,h,e.symm_apply_apply i⟩

theorem mono {s t : Finset (Fin n)} (h : s ⊆ t) : pull e s ⊆ pull e t :=
  image_mono e.symm h

theorem unique : Function.Injective (fun j : Cut n => pull e (whole j)) := by
  intro j k eq
  change pull e (whole j) = pull e (whole k) at eq
  have same : whole j = whole k := by
    ext i
    obtain ⟨x,rfl⟩ := e.surjective i
    rw [← mem e,← mem e,eq]
  exact le_antisymm (le_of_not_gt fun h => separate h same.symm)
    (le_of_not_gt fun h => separate h same)

def build (A : Stations X) (sep : ∀ i j, e i < e j → A.atX i + 1 ≤ A.atX j) :
    Splits X (Cut n) A where
  span j := pull e (whole j)
  lo j := pull e (left j)
  hi j := pull e (right j)
  split j := by rw [children]; exact image_union _ _
  low j := by
    obtain ⟨a,b,c⟩ := order j
    exact (present a (b.le.trans c)).image e.symm
  high j := by
    obtain ⟨_,b,c⟩ := order j
    exact (present b c).image e.symm
  order _ i hi j hj :=
    sep i j ((inside.mp ((mem e).mp hi)).2.trans_le (inside.mp ((mem e).mp hj)).1)
  unique := unique e
  nested j k := by
    rcases lt_trichotomy j k with h|h|h
    · rcases later h with l|r
      · exact .inr (.inl (mono e l))
      · exact .inr (.inr (.inl (mono e r)))
    · subst k; exact .inl Subset.rfl
    · left
      apply mono
      rw [children k]
      exact (later h).elim (fun l => l.trans subset_union_left)
        (fun r => r.trans subset_union_right)

#print axioms build
end
end TriangleTree.Balance.Zigzag
