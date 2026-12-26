import DividerPoseSafe
import DividerOrigin

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

def finish : Blade I → ℝ := Sum.elim
  (fun l => flat .left ((Z.board S).row l)) (fun k => flat .right ((Z.board S).col k))

theorem five_lt (b : Blade I) : five r < finish Z S b := by
  rcases b with l|k
  · exact (soundL Z S l).five_lt
  · exact (soundR Z S k).five_lt

structure Release (q : Blade I → ℝ) : Prop where
  span : ∀ b, five r ≤ q b ∧ q b ≤ finish Z S b
  left : ∀ i j, Z.rowNum j < Z.rowNum i →
    q (.inl j) = five r ∨ q (.inl i) = finish Z S (.inl i)
  right : ∀ i j, Z.colNum j < Z.colNum i →
    q (.inr j) = five r ∨ q (.inr i) = finish Z S (.inr i)
  cross : (∀ k, q (.inr k) = five r) ∨ (∀ l, q (.inl l) = finish Z S (.inl l))

def dial (r : ℝ) (p : Signals I) : Blade I → ℝ :=
  Sum.elim (fun l => r^27*readL p l/2) (fun k => r^27*readR p k/2)

def Stage (q : Blade I → ℝ) :=
  (∃ p ∈ clear (padded I) (selector I) (marked I), q = dial r p) ∨ Release Z S q

def put (q : Blade I → ℝ) : Blade I → SaddlePolygon.Point → V :=
  Sum.elim (fun l => move .left ((Z.board S).row l) (q (.inl l)))
    (fun k => move .right ((Z.board S).col k) (q (.inr k)))

def blade (b : Blade I) := convexHull ℝ ((Z.board S).generators b)

end FreeNet.Distributed.Twelve.Front
