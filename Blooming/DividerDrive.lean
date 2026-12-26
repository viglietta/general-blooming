import DividerLine
import DividerSpineMount
import DividerPoseBoard

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open SaddleMount.DividerPose DividerLine

variable {D : ℝ}

structure Angles (I : SingleCut.Instance n) where
  sn : ℕ → ℝ
  cs : ℕ → ℝ
  circle : ∀ j, sn j ^ 2 + cs j ^ 2 = 1

namespace Angles
variable (a : Angles I) (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D)

def idle : Pivot := ⟨⟨0,0,1⟩,⟨0,0,0⟩,0,1⟩

def row (i : Fin (groups I)) := Z.rowNum (Z.P.left (i,false))
def col (i : Fin (groups I)) := Z.colNum (Z.P.right (i.succ,false))

def pL (i : Fin (groups I)) := Lever.pivotL r
  (slopeAt S.leftChain (row Z i)) (aimAt S.leftChain (row Z i))
  (a.sn (2*i.val)) (a.cs (2*i.val))
def pR (i : Fin (groups I)) := Lever.pivotR r
  (slopeAt S.rightChain (col Z i)) (aimAt S.rightChain (col Z i))
  (a.sn (2*i.val+1)) (a.cs (2*i.val+1))

def L (m : ℕ) := if h : m < 2*groups I ∧ m%2 = 0 then
  a.pL Z S ⟨m/2,by omega⟩ else idle
def R (m : ℕ) := if h : m < 2*groups I ∧ m%2 = 1 then
  a.pR Z S ⟨m/2,by omega⟩ else idle

def pose (p : FreeNet.Distributed.Room (Bits I) (Rows I)) : Pose I :=
  ⟨readL p,readR p,a.L Z S,a.R Z S⟩

theorem left (i : Fin (groups I)) : a.L Z S (2*i.val) = a.pL Z S i := by
  unfold L
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem right (i : Fin (groups I)) : a.R Z S (2*i.val+1) = a.pR Z S i := by
  unfold R
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem indexL (l : Row I) :
    |((Z.board S).row l).i| ≤ 1/(1000*r) := by
  change |(Z.rowNum l:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (place_le _ _)).trans S.left.room

theorem indexR (k : Col I) :
    |((Z.board S).col k).i| ≤ 1/(1000*r) := by
  change |(Z.colNum k:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (place_le _ _)).trans S.right.room

include hD
theorem rowPhysical (i : Fin (groups I)) :
    Lever.Physical r D (slopeAt S.leftChain (row Z i)) (aimAt S.leftChain (row Z i)) (row Z i) :=
  physical S.left (s:=1) (by norm_num) (Fintype.card_pos_iff.mpr ⟨.s⟩)
    hD.large hD.left _ (Z.row_lower i) (place_le _ _)

theorem colPhysical (i : Fin (groups I)) :
    Lever.Physical r D (slopeAt S.rightChain (col Z i)) (aimAt S.rightChain (col Z i)) (col Z i) :=
  physical S.right (s:=-1) (by norm_num) (Fintype.card_pos_iff.mpr ⟨.g⟩)
    hD.large hD.right _ (Z.col_lower i) (place_le _ _)

theorem armsL (i : Fin (groups I)) :
    let arm := fun c => (a.L Z S (2*i.val)).arm
      ((Z.board S).row (Z.P.left (i,c))).i ((Z.board S).col (Z.P.right (i.castSucc,c))).i
    49/100 ≤ arm false ∧ arm true ≤ -(49/100) := by
  have f := rowPhysical Z S hD i
  have e (c : Bool) := Lever.ends f.toSmall f.tilt
    ((Z.board S).row (Z.P.left (i,c))).row
    ((Z.board S).col (Z.P.right (i.castSucc,c))).row f.index f.close
  dsimp only
  rw [a.left,pL,Lever.armL,Lever.armL]
  refine ⟨(e false).1 rfl,(e true).2 ?_⟩
  change (Z.rowNum (Z.P.left (i,false)):ℝ)+1 ≤ (Z.rowNum (Z.P.left (i,true)):ℝ)
  exact_mod_cast Nat.succ_le_of_lt (Z.row_ends i)

theorem armsR (i : Fin (groups I)) :
    let arm := fun c => (a.R Z S (2*i.val+1)).arm
      ((Z.board S).row (Z.P.left (i,c))).i ((Z.board S).col (Z.P.right (i.succ,c))).i
    arm false ≤ -(49/100) ∧ 49/100 ≤ arm true := by
  have f := colPhysical Z S hD i
  have e (c : Bool) := Lever.ends f.toSmall f.tilt
    ((Z.board S).col (Z.P.right (i.succ,c))).row
    ((Z.board S).row (Z.P.left (i,c))).row f.index f.close
  dsimp only
  rw [a.right,pR,Lever.armR,Lever.armR]
  refine ⟨neg_le_neg ((e false).1 rfl),le_neg.mpr ((e true).2 ?_)⟩
  change (Z.colNum (Z.P.right (i.succ,false)):ℝ)+1 ≤ (Z.colNum (Z.P.right (i.succ,true)):ℝ)
  exact_mod_cast Nat.succ_le_of_lt (Z.col_ends i.succ)

#print axioms armsL
#print axioms armsR
end Angles
end FreeNet.Distributed.Twelve
