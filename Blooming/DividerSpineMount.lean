import DividerSpineIncidence
import DividerFamily

noncomputable section
namespace FreeNet.Distributed.Twelve
open DividerSpine
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

theorem place_mono_iff {A : Type} [Fintype A] {f : A → ℕ} {a b : A} :
    place f a ≤ place f b ↔ f a ≤ f b := by
  constructor
  · exact fun h => le_of_not_gt fun e => (place_lt e).not_ge h
  · intro h
    apply Finset.card_le_card
    exact fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans h⟩

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}

namespace Scheme
variable (Z : Scheme I)

def rowFirst (i : Fin (groups I)) := Z.P.left (i,false)
def colFirst (i : Fin (groups I)) := Z.P.right (i.succ,false)

theorem row_key (i : Fin (groups I)) : Z.rowKey (Z.rowFirst i) = 4*(2*i.val+1) := by
  unfold rowFirst rowKey priority
  rw [Z.D.left_phase,Z.D.left_rank]
  rfl

theorem col_key (i : Fin (groups I)) : Z.colKey (Z.colFirst i) = 4*(2*(i.val+1)) := by
  unfold colFirst colKey priority
  rw [Z.D.right_phase,Z.D.right_rank]
  rfl

theorem row_first_ge (i : Fin (groups I)) : 2 ≤ Z.rowNum (Z.rowFirst i) := by
  have h : Z.rowKey Z.D.leftHub < Z.rowKey (Z.rowFirst i) := by
    rw [Z.row_key,rowKey,priority,Z.D.left_hub]
    have h := Z.D.position_bound (.inl Z.D.leftHub)
    simp only [DividerTree.phase]
    omega
  exact (Nat.succ_le_succ (place_pos Z.rowKey Z.D.leftHub)).trans (place_lt h)

theorem col_first_ge (i : Fin (groups I)) : 2 ≤ Z.colNum (Z.colFirst i) := by
  have h : Z.colKey (Z.P.right (0,false)) < Z.colKey (Z.colFirst i) := by
    rw [Z.col_key,colKey,priority,Z.D.right_phase,Z.D.right_rank]
    simp [DividerTree.extremity]
  exact (Nat.succ_le_succ (place_pos Z.colKey _)).trans (place_lt h)

def rowMark (i : Fin (groups I)) := Z.rowNum (Z.rowFirst i) - 2
def colMark (i : Fin (groups I)) := Z.colNum (Z.colFirst i) - 2

theorem row_mark_strict : StrictMono Z.rowMark := by
  intro i j h
  have e : Z.rowKey (Z.rowFirst i) < Z.rowKey (Z.rowFirst j) := by
    rw [Z.row_key,Z.row_key]
    omega
  have a : Z.rowNum (Z.rowFirst i) < Z.rowNum (Z.rowFirst j) := place_lt e
  have b := Z.row_first_ge i
  unfold rowMark
  omega

theorem col_mark_strict : StrictMono Z.colMark := by
  intro i j h
  have e : Z.colKey (Z.colFirst i) < Z.colKey (Z.colFirst j) := by
    rw [Z.col_key,Z.col_key]
    omega
  have a : Z.colNum (Z.colFirst i) < Z.colNum (Z.colFirst j) := place_lt e
  have b := Z.col_first_ge i
  unfold colMark
  omega

theorem row_after (l : Row I) (i : Fin (groups I)) :
    i.val < DividerSpine.index false (Z.D.mount (.inl l)) ↔ Z.rowMark i < Z.rowNum l - 1 := by
  have a : 1 ≤ Z.rowNum l := place_pos _ _
  have b := Z.row_first_ge i
  have e : Z.rowMark i < Z.rowNum l - 1 ↔ Z.rowNum (Z.rowFirst i) ≤ Z.rowNum l := by
    unfold rowMark
    omega
  rw [e,rowNum,rowNum,place_mono_iff,Z.row_key,rowKey,priority]
  have z := Z.D.position_bound (.inl l)
  rcases Z.D.left_chain l with h|⟨m,h⟩ <;> rw [h] <;>
    simp only [DividerSpine.index,DividerTree.phase,show false.toNat = 0 by rfl,ite_true] <;> omega

theorem col_after (k : Col I) (i : Fin (groups I)) :
    i.val < DividerSpine.index true (Z.D.mount (.inr k)) ↔ Z.colMark i < Z.colNum k - 1 := by
  have a : 1 ≤ Z.colNum k := place_pos _ _
  have b := Z.col_first_ge i
  have e : Z.colMark i < Z.colNum k - 1 ↔ Z.colNum (Z.colFirst i) ≤ Z.colNum k := by
    unfold colMark
    omega
  rw [e,colNum,colNum,place_mono_iff,Z.col_key,colKey,priority]
  have z := Z.D.position_bound (.inr k)
  rcases Z.D.right_chain k with h|⟨m,h⟩ <;> rw [h] <;>
    simp only [DividerSpine.index,DividerTree.phase,show true.toNat = 1 by rfl,ite_true] <;> omega

end Scheme

namespace Scale
variable (S : Scale I r D)

def leftChain : Chain := S.left.chain
    (Fintype.card_pos_iff.mpr ⟨.s⟩) (s:=1) (by norm_num)
def rightChain : Chain := S.right.chain
    (Fintype.card_pos_iff.mpr ⟨.g⟩) (s:=-1) (by norm_num)

theorem width_eq : S.leftChain.w = S.rightChain.w := rfl

end Scale

namespace Scheme
variable (Z : Scheme I) (S : Scale I r D)

def rowCuts : Cuts S.leftChain (groups I) where
  mark := Z.rowMark
  sorted := Z.row_mark_strict
  within := by
    intro i
    change Z.rowNum (Z.rowFirst i) - 2 < Fintype.card (Row I)-1
    have h : Z.rowNum (Z.rowFirst i) ≤ Fintype.card (Row I) := place_le _ _
    have f := Z.row_first_ge i
    omega

def colCuts : Cuts S.rightChain (groups I) where
  mark := Z.colMark
  sorted := Z.col_mark_strict
  within := by
    intro i
    change Z.colNum (Z.colFirst i) - 2 < Fintype.card (Col I)-1
    have h : Z.colNum (Z.colFirst i) ≤ Fintype.card (Col I) := place_le _ _
    have f := Z.col_first_ge i
    omega

def panel := Panel (Z.rowCuts S) (Z.colCuts S)

variable {u v : ℝ} {p : DividerTree.Support (groups I)}

theorem row_owner (l : Row I)
    (h : S.leftChain.Attached (Z.rowNum l-1) (-S.leftChain.T*v) u) :
    Z.panel S p u v ↔ p = Z.D.mount (.inl l) := by
  apply left_owner (Z.rowCuts S) (Z.colCuts S)
    (Nat.sub_le_sub_right (place_le Z.rowKey l) 1) h (Z.row_after l)
  rcases Z.D.left_chain l with e|⟨i,e⟩ <;> rw [e] <;> rfl

theorem col_owner (k : Col I)
    (h : S.rightChain.Attached (Z.colNum k-1) (-S.rightChain.T*u) v) :
    Z.panel S p u v ↔ p = Z.D.mount (.inr k) := by
  apply right_owner (Z.rowCuts S) (Z.colCuts S) S.width_eq
    (Nat.sub_le_sub_right (place_le Z.colKey k) 1) h (Z.col_after k)
  rcases Z.D.right_chain k with e|⟨i,e⟩ <;> rw [e] <;> rfl

theorem panels :
    S.leftChain.Frame S.rightChain u v ↔ ∃ p, Z.panel S p u v :=
  partition _ _

theorem row_edge (i : Fin (groups I)) :
    Z.panel S (before false i) u v ∧ Z.panel S (some (false,i)) u v ↔
    -S.leftChain.T*v = S.leftChain.cut (Z.rowMark i) u ∧
    u ∈ Set.Icc (mid (Z.rowMark i)) (S.leftChain.exit (Z.rowMark i)) :=
  left_edge (Z.rowCuts S) (Z.colCuts S) i

theorem col_edge (i : Fin (groups I)) :
    Z.panel S (before true i) u v ∧ Z.panel S (some (true,i)) u v ↔
    -S.rightChain.T*u = S.rightChain.cut (Z.colMark i) v ∧
    v ∈ Set.Icc (mid (Z.colMark i)) (S.rightChain.exit (Z.colMark i)) :=
  right_edge (Z.rowCuts S) (Z.colCuts S) i S.width_eq

#print axioms row_owner
#print axioms col_owner
#print axioms panels
#print axioms row_edge
#print axioms col_edge
end Scheme
end FreeNet.Distributed.Twelve
