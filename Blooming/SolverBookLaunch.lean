import SolverBookAngle
import SolverBookSchedule
import SolverBookDefinite

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open Attach Deck

variable {δ : ℝ} {P Q X Y : V} {v : Blade I → ℝ} {f g : Face} {θ : ℝ}

open FreeNet.Distributed.Twelve.Front (dial)

def first (t : ℝ) := startAngle (footL I S) (footR I T) t

variable (w : |δ| ≤ 3)

structure Launch (t : ℝ) : Prop where
  start : Passage S T w (dial r (home I)) (first S T t)
  stop : Passage S T w (finish S T) Real.pi
  path : I.canReverse → Nonempty (Schedule S T w (first S T t))

theorem launch (lo : r^2 ≤ δ) {t : ℝ} (g : 0 < t) (m : t ≤ r^140) :
    Launch S T w t := by
  obtain ⟨R⟩ := compact_route S T
  have a := chart_ok (binding I S T) g m
  have h : 0 < first S T t := a.1
  have b : first S T t ≤ Real.pi :=
    a.2.1.trans (by linarith only [Real.pi_pos])
  have z : Fine r (first S T t) := a.2.2.1
  have k {v : Blade I → ℝ} (s : v ∈ R.K) : Passage S T w v (first S T t) :=
    ⟨R.stage _ s,h,b,.inl (z.narrow S.toSmall),fun i j => precise S T w lo i j (R.stage _ s) z⟩
  refine ⟨k R.start,final_turn S T w (R.stage _ R.stop) Real.pi_pos le_rfl,?_⟩
  intro yes
  obtain ⟨F⟩ := R.flight yes b
  refine ⟨⟨F.dialAt,F.aperture,F.cont,F.swing,F.start,F.stop,F.first,F.last,F.order,?_⟩⟩
  intro x
  rcases F.order x with o|o
  · rw [o]
    exact k (F.mem x)
  rw [o]
  exact final_turn S T w (R.stage _ R.stop) (h.trans_le (F.bound x).1) (F.bound x).2

#print axioms launch
end TriangleTree.Book.Clear
