import SolverSampleLayoutFractions
import SolverSampleLayoutGeometry

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open FanSample.Clip (Interval)

def flip (s : Interval) : Interval :=
  ⟨1-s.u,1-s.l,sub_nonneg.mpr s.high,sub_lt_sub_left s.lt 1,sub_le_self _ s.low⟩

variable {Y : Type} (e : Y ≃ Fin n) (l : Y → Interval) (s : Interval) (f : ℝ)
    (C : Balance.Chain n) (d : Side) (r : ℝ) (b : V)

theorem near_index (i : Y) :
    line (old C d r b) (fractions e l s f) (2*(e i).val) =
      trim (vertex C d r (e i).val) (vertex C d r ((e i).val+1)) (l i).l := by
  have h := (e i).isLt
  rw [line,even,e.symm_apply_apply,mark,show (2*(e i).val)/2 = (e i).val by omega,
    old_at C d r b h.le,old_at C d r b h]

theorem far_index (i : Y) :
    line (old C d r b) (fractions e l s f) (2*(e i).val+1) =
      trim (vertex C d r (e i).val) (vertex C d r ((e i).val+1)) (l i).u := by
  have h := (e i).isLt
  rw [line,odd,e.symm_apply_apply,mark,show (2*(e i).val+1)/2 = (e i).val by omega,
    old_at C d r b h.le,old_at C d r b h]

theorem own_index :
    line (old C d r b) (fractions e l s f) (2*n) =
      trim (vertex C d r n) b s.l := by
  rw [line,far_first,mark,show (2*n)/2 = n by omega,old_at C d r b le_rfl,old_end]

theorem opp_index :
    line (old C d r b) (fractions e l s f) (2*n+1) =
      trim (vertex C d r n) b s.u := by
  rw [line,far_last,mark,show (2*n+1)/2 = n by omega,old_at C d r b le_rfl,old_end]

theorem tail_index :
    line (old C d r b) (fractions e l s f) (2*n+2) =
      trim b (vertex C d r 0) f := by
  rw [line,connector,mark,show (2*n+2)/2 = n+1 by omega,old_end]
  simp [old]

theorem flipped (h : 0 < n)
    (a : ∀ i, (l i).u = 1 ↔ (e i).val = 0) (b : ∀ i, 0 < (l i).l)
    (c : 0 < s.l) (p : s.u < 1) :
    Fractions n (fractions e (fun i => flip (l i)) (flip s) s.l) := by
  refine pack _ _ _ _ h ?_ ?_ (sub_pos.mpr p) (sub_lt_self _ c) c (s.lt.trans p)
  · intro i
    exact sub_eq_zero.trans (eq_comm.trans (a i))
  exact fun i => sub_lt_self _ (b i)

#print axioms near_index
#print axioms flipped
end Layout
end TriangleTree.Book.Clear.Order
