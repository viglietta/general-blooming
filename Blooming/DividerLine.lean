import DividerAxis
import DividerFamily

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open DividerSpine

structure RoomFor (I : SingleCut.Instance n) (D : ℝ) : Prop where
  large : 12 ≤ D
  left : (Fintype.card (Row I) : ℝ) ≤ D/3
  right : (Fintype.card (Col I) : ℝ) ≤ D/3

theorem adequate (I : SingleCut.Instance n) : ∃ D, RoomFor I D := by
  refine ⟨12 + 3*(Fintype.card (Row I) : ℝ) + 3*(Fintype.card (Col I) : ℝ),?_⟩
  constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Row I)),
    Nat.cast_nonneg (α:=ℝ) (Fintype.card (Col I))]

namespace Scheme
variable (Z : Scheme I)

theorem row_lower (i : Fin (groups I)) : 2 ≤ Z.rowNum (Z.P.left (i,false)) := by
  have e : Z.rowKey Z.D.leftHub < Z.rowKey (Z.P.left (i,false)) := by
    unfold rowKey priority
    rw [Z.D.left_hub,Z.D.left_phase]
    have := Z.D.position_bound (.inl Z.D.leftHub)
    change 4*0+_ < _
    omega
  exact lt_of_le_of_lt (place_pos _ _) (place_lt e)

theorem col_lower (i : Fin (groups I)) : 2 ≤ Z.colNum (Z.P.right (i.succ,false)) := by
  have e : Z.colKey (Z.P.right (0,false)) < Z.colKey (Z.P.right (i.succ,false)) := by
    unfold colKey priority
    rw [Z.D.right_phase,Z.D.right_phase,Z.D.right_rank,Z.D.right_rank,Fin.val_succ,Fin.val_zero]
    omega
  exact lt_of_le_of_lt (place_pos _ _) (place_lt e)

end Scheme

namespace DividerLine
variable {N : ℕ} {D s : ℝ}

def slopeAt (C : Chain) (m : ℕ) := (slope C.I (m-2+1) + C.adjust (m-2))*C.w
def aimAt (C : Chain) (m : ℕ) := C.I (m-2+1) + 1/2

theorem through (C : Chain) (m : ℕ) (y : ℝ) :
    C.cut (m-2) (-y*C.w) = aimAt C m + slopeAt C m*y := by
  unfold Chain.cut aimAt slopeAt
  ring

theorem physical (S : Space r N) (sign : s*s = 1) (p : 0 < N)
    (large : 12 ≤ D) (room : (N:ℝ) ≤ D/3)
    (m : ℕ) (h : 2 ≤ m) (hm : m ≤ N) :
    let C := S.chain p sign
    Lever.Physical r D (slopeAt C m) (aimAt C m) m := by
  let C := S.chain p sign
  have hl : m-2 < C.n := by change m-2 < N-1; omega
  have h₁ := C.slope_bound (Nat.succ_le_of_lt hl)
  have h₂ := C.adjust_bounds hl
  have r₁ : (m:ℝ) ≤ N := Nat.cast_le.mpr hm
  have r₂ : (↑(m-2+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show m-2+1 ≤ N by omega)
  have d : 1 ≤ 1/r := (le_div_iff₀ S.pos).mpr (by linarith [S.tiny])
  refine ⟨S.toSmall,?_,?_,?_,?_,large⟩
  · have bound : |slope C.I (m-2+1) + C.adjust (m-2)| ≤ 3/r := by
      rw [abs_le,show (3:ℝ)/r = 3*(1/r) by ring]
      constructor <;> linarith only [h₁,h₂,r₂,S.fits,d]
    have hr := S.pos
    have k := Pair.abs_prod bound (abs_of_pos (pow_pos hr 40)).le
    rw [show 3/r*r^40 = 3*r^39 by field_simp] at k
    exact k
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact r₁.trans S.fits
  · have a := S.aim sign (show m-2+1 < N by omega)
    have e : (↑(m-2+1:ℕ):ℝ)+1 = m := by exact_mod_cast (show m-2+1+1 = m by omega)
    rw [e] at a
    change |interceptAt r s (m-2+1)+1/2-((m:ℝ)+1/2)| ≤ 1/1000
    rwa [add_sub_add_right_eq_sub]
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact r₁.trans room

end DividerLine
#print axioms DividerLine.physical
end FreeNet.Distributed.Twelve
