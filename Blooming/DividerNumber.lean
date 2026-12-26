import DividerBoard

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open DividerTree

def place {A : Type} [Fintype A] (key : A → ℕ) (a : A) : ℕ :=
  (Finset.univ.filter fun b => key b ≤ key a).card

theorem place_pos {A : Type} [Fintype A] (f : A → ℕ) (a : A) : 1 ≤ place f a :=
  Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩

theorem place_le {A : Type} [Fintype A] (f : A → ℕ) (a : A) :
    place f a ≤ Fintype.card A := Finset.card_le_univ _

theorem place_lt {A : Type} [Fintype A] {f : A → ℕ} {a b} (h : f a < f b) :
    place f a < place f b := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_,fun bad => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans h.le⟩
  · exact h.not_ge (Finset.mem_filter.mp (bad
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b,le_rfl⟩))).2

theorem place_sep {A : Type} [Fintype A] {f : A → ℕ} (inj : Function.Injective f)
    (a b : A) (h : a ≠ b) :
    (place f a : ℝ)+1 ≤ place f b ∨ (place f b : ℝ)+1 ≤ place f a := by
  rcases lt_or_gt_of_ne (inj.ne h) with e|e
  · exact .inl (by exact_mod_cast Nat.succ_le_of_lt (place_lt e))
  · exact .inr (by exact_mod_cast Nat.succ_le_of_lt (place_lt e))

theorem all_places {A : Type} [Fintype A] {f : A → ℕ} (inj : Function.Injective f)
    (j : ℕ) (a : 1 ≤ j) (b : j ≤ Fintype.card A) : ∃ i, place f i = j := by
  let g : A → Fin (Fintype.card A) := fun i =>
    ⟨place f i - 1,by have := place_pos f i; have := place_le f i; omega⟩
  have hg : Function.Injective g := by
    intro x y h
    have e : place f x - 1 = place f y - 1 := congrArg Fin.val h
    have p := place_pos f x
    have q := place_pos f y
    apply inj
    rcases lt_trichotomy (f x) (f y) with l|l|l
    · have := place_lt l
      omega
    · exact l
    · have := place_lt l
      omega
  have sur := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg,by rw [Fintype.card_fin]⟩
  obtain ⟨i,h⟩ := sur.2 ⟨j-1,by omega⟩
  have e : place f i - 1 = j - 1 := congrArg Fin.val h
  have := place_pos f i
  exact ⟨i,by omega⟩

theorem phase_inj {q : ℕ} : Function.Injective (DividerTree.phase (q:=q)) := by
  rintro (_|⟨_|_,i⟩) (_|⟨_|_,j⟩) e <;> simp [DividerTree.phase] at * <;>
    omega

namespace Scheme
variable (Z : Scheme I)

def priority (b : Blade I) := 4*DividerTree.phase (Z.D.mount b) + Z.D.position b
def rowKey (l : Row I) := Z.priority (.inl l)
def colKey (k : Col I) := Z.priority (.inr k)
def rowNum (l : Row I) := place Z.rowKey l
def colNum (k : Col I) := place Z.colKey k

theorem priority_eq {a b} (e : Z.priority a = Z.priority b) :
    Z.D.mount a = Z.D.mount b ∧ Z.D.position a = Z.D.position b := by
  have := Z.D.position_bound a
  have := Z.D.position_bound b
  unfold priority at e
  exact ⟨phase_inj (by omega),by omega⟩

theorem row_inj : Function.Injective Z.rowKey := by
  intro a b eq
  obtain ⟨x,y⟩ := Z.priority_eq (a:=.inl a) (b:=.inl b) eq
  exact Z.D.left_unique x y

theorem col_inj : Function.Injective Z.colKey := by
  intro a b eq
  obtain ⟨x,y⟩ := Z.priority_eq (a:=.inr a) (b:=.inr b) eq
  exact Z.D.right_unique x y

theorem row_ends (i : Fin (groups I)) :
    Z.rowNum (Z.P.left (i,false)) < Z.rowNum (Z.P.left (i,true)) := by
  apply place_lt (f:=Z.rowKey)
  unfold rowKey priority
  rw [Z.D.left_rank,Z.D.left_rank,Z.D.left_phase,Z.D.left_phase]
  simp [extremity]

theorem col_ends (i : Fin (groups I+1)) :
    Z.colNum (Z.P.right (i,false)) < Z.colNum (Z.P.right (i,true)) := by
  apply place_lt (f:=Z.colKey)
  unfold colKey priority
  rw [Z.D.right_rank,Z.D.right_rank,Z.D.right_phase,Z.D.right_phase]
  simp [extremity]

end Scheme

#print axioms all_places
#print axioms Scheme.row_ends
#print axioms Scheme.col_ends
end FreeNet.Distributed.Twelve
