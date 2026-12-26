import DividerBlade
import DividerEscape
import SolverShellShiftSamples

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

abbrev Row (I : SingleCut.Instance n) := L (X (Bits I) (Rows I))
abbrev Col (I : SingleCut.Instance n) := R (Y (Bits I) (Rows I))
abbrev entry (I : SingleCut.Instance n) := rect (padded I) (selector I) (marked I)

variable (Z : Scheme I)

theorem row_live (l : Row I) : (Z.P.totalL l).Nonempty := by
  have one (k : Col I) (h : (entry I l k).isSome) : (Z.P.totalL l).Nonempty :=
    ⟨k,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  rcases l with (i|⟨m,c⟩)|_|_|_|_|_
  · exact one (.b (.inr (index (.inl i),false))) (by simp [entry,rect])
  · exact one (.b (.inr (m,false))) (by simp [entry,rect])
  · exact one .g rfl
  · exact one .g rfl
  · exact one .g rfl
  · exact one (.b (.inr (⟨last (Bits I) (Rows I),Nat.lt_succ_self _⟩,false))) (by simp only [entry,rect,ite_true]; rfl)
  · exact one (.b (.inr (⟨last (Bits I) (Rows I),Nat.lt_succ_self _⟩,false))) (by simp only [entry,rect,ite_true]; rfl)

theorem col_live (k : Col I) : (Z.P.totalR k).Nonempty := by
  have one (l : Row I) (h : (entry I l k).isSome) : (Z.P.totalR k).Nonempty :=
    ⟨l,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  rcases k with (i|⟨m,c⟩)|_|_|_
  · exact one (.x (.inr (index (.inr i),false))) (by simp [entry,rect])
  · exact one (.x (.inr (m,false))) (by simp [entry,rect])
  · exact one .s rfl
  · exact one .s rfl
  · exact one .s rfl

structure Board (Z : Scheme I) (r : ℝ) where
  small : Pair.Small r
  row : Row I → Rail r
  col : Col I → Rail r
  positive : ∀ l, 1 ≤ (row l).i
  positive' : ∀ k, 1 ≤ (col k).i
  left : ∀ l, (row l).s = 1
  right : ∀ k, (col k).s = -1
  separate : ∀ l m, l ≠ m → (row l).i+1 ≤ (row m).i ∨ (row m).i+1 ≤ (row l).i
  separate' : ∀ k j, k ≠ j → (col k).i+1 ≤ (col j).i ∨ (col j).i+1 ≤ (col k).i
  wall : Row I → Col I → ℝ
  smallWall : ∀ l k, Z.P.guard l k → 0 < wall l k ∧ wall l k ≤ r^44

namespace Board
variable {Z} (B : Board Z r)

def shift (l : Row I) (k : Col I) :=
  if Z.P.guard l k then B.wall l k / 40 else ordinaryOffset r

theorem offset (l k) : B.shift l k = ordinaryOffset r ∨
    ∃ w : ℝ, 0 < w ∧ w ≤ r^44 ∧ B.shift l k = w/40 := by
  unfold shift
  split
  · rename_i h
    exact .inr ⟨_,(B.smallWall _ _ h).1,(B.smallWall _ _ h).2,rfl⟩
  · exact .inl rfl

theorem ordinary {l k a b} (h : entry I l k = some (a,b)) :
    B.shift l k = ordinaryOffset r := by
  have ng : ¬ Z.P.guard l k := fun hg => by
    have e : entry I l k = none := Z.P.unused hg
    rw [h] at e
    contradiction
  simp only [shift,ng,ite_false]

def leftStrip (l : Row I) : Strip r (Col I) where
  toRail := B.row l
  small := B.small
  site k := (B.col k).i
  band k := sndBand (entry I l k)
  shift := B.shift l
  active := Z.P.totalL l
  first := B.positive'
  last k := (le_abs_self _).trans (B.col k).row
  sep := B.separate'
  bands k := (Distributed.rect_bands _ _ _ l k).2
  offset j _ := B.offset l j
  live := row_live Z l
  budget := by
    rcases Z.cheapL l with h|⟨jj,a,kk,b,e,⟨p,q,x,h⟩,⟨y,z,t,g⟩,w⟩
    · exact .inl h
    refine .inr ⟨jj,a,kk,b,e,⟨B.ordinary x,?_⟩,⟨B.ordinary t,?_⟩,w⟩
    · unfold entry; rw [x]; exact h
    · unfold entry; rw [t]; exact g

def rightStrip (k : Col I) : Strip r (Row I) where
  toRail := B.col k
  small := B.small
  site l := (B.row l).i
  band l := fstBand (entry I l k)
  shift l := B.shift l k
  active := Z.P.totalR k
  first := B.positive
  last l := (le_abs_self _).trans (B.row l).row
  sep := B.separate
  bands l := (Distributed.rect_bands _ _ _ l k).1
  offset l _ := B.offset l k
  live := col_live Z k
  budget := by
    rcases Z.cheapR k with h|⟨jj,a,kk,b,e,⟨p,q,x,h⟩,⟨y,z,t,g⟩,w⟩
    · exact .inl h
    refine .inr ⟨jj,a,kk,b,e,⟨B.ordinary x,?_⟩,⟨B.ordinary t,?_⟩,w⟩
    · unfold entry; rw [x]; exact h
    · unfold entry; rw [t]; exact g

def bladeL (l : Row I) := (B.leftStrip l).sampledPolygon
def bladeR (k : Col I) := (B.rightStrip k).sampledPolygon

theorem bladeL_generators (l : Row I) : (B.bladeL l).G = (B.leftStrip l).samples :=
  (B.leftStrip l).sampled_exact

theorem bladeR_generators (k : Col I) : (B.bladeR k).G = (B.rightStrip k).samples :=
  (B.rightStrip k).sampled_exact

def generators : Blade I → Set Point :=
  Sum.elim (fun l => ((B.bladeL l).G : Set Point)) (fun k => ((B.bladeR k).G : Set Point))

def sides : Blade I → ℕ :=
  Sum.elim (fun l => (B.bladeL l).poly.verts.card) (fun k => (B.bladeR k).poly.verts.card)

theorem sizes (b : Blade I) : 3 ≤ B.sides b ∧ B.sides b ≤ allowance I Z.P b := by
  rcases b with l|k
  · exact (B.bladeL l).sides
  · exact (B.bladeR k).sides

abbrev layout := DividerTree.cover Z.D.mount B.sides

theorem tree :
    B.layout.IsTree ∧ (∀ f, DividerTree.sides Z.D.mount B.sides f ≤ 12) ∧
    Nat.card {e : B.layout.Face × B.layout.Face // B.layout.Keeps e.1 e.2} + 1 =
      Nat.card B.layout.Face ∧
    Nat.card B.layout.Face ≤ 600 * size I + 1700 :=
  Z.tree_bound B.sides B.sizes

#print axioms bladeL
#print axioms bladeR
#print axioms tree
end Board
end FreeNet.Distributed.Twelve
