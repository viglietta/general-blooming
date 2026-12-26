import SolverWingLayout
import SolverWingRepPins
import SolverBookDriven

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry Corner)
open Blade.Joint.Error (Close)
open SaddleShell (Point Placement)
open SaddleKin (coords V Side)
open Book.Attach Balance.Zigzag
open Book.Clear Book.Clear.Order.Layout
open FanSample.Clip (Interval)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
namespace Strip
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {u : ℕ → Point}
    {F : Tile d n → Entry a}
variable {k : ℕ} {I : SingleCut.Instance k} {δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval}

open PageFace
def leftSteps {G : Tile .left (Fintype.card (A I)) → Entry a}
    (p : PinsL S T w s l u)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (l i).l ≤ r^142 ∧ 1-(l i).u ≤ r^142)
    (model : ∀ x, (G x).model = face u x)
    (driven : ∀ x, Driven S T θ (.inl none) b (G x)) :
    Trimmed b (leftChain (K:=I) S) .left r (atLevel G) (atBar G) :=
  let U : PageFace b u G :=
    ⟨_,_,model,fun x => (driven x).start,fun x => (driven x).stop⟩
  U.trimmed (repLEFT p lo hi small)

open FanSample.Deck (base vertices)
theorem leftBar {G : Tile .left (Fintype.card (A I)) → Entry a}
    (p : PinsL S T w s l u) (model : ∀ x, (G x).model = face u x) (i : A I) :
    base (rowTrim S T w i (l i)) ⊆ vertices (atBar G (orderL I i)).model := by
  rw [atBar,model]
  change (_ : Set Point) ⊆ {u (rep .left (Fintype.card (A I)) ((orderL I i).val+1)), u (2*(orderL I i).val),u (2*(orderL I i).val+1)}
  rw [p.near,p.far]
  exact Set.subset_insert _ _

open PageFace
def rightSteps {G : Tile .right (Fintype.card (B I)) → Entry a}
    (p : PinsR S T w s t u)
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142)
    (small : ∀ i, (t i).l ≤ r^142 ∧ 1-(t i).u ≤ r^142)
    (model : ∀ x, (G x).model = face u x)
    (driven : ∀ x, Driven S T θ (.inr none) b (G x)) :
    Trimmed b (rightChain (K:=I) T) .right r (atLevel G) (atBar G) :=
  let U : PageFace b u G :=
    ⟨_,_,model,fun x => (driven x).start,fun x => (driven x).stop⟩
  U.trimmed (repRIGHT p lo hi small)

theorem rightBar {G : Tile .right (Fintype.card (B I)) → Entry a}
    (p : PinsR S T w s t u) (model : ∀ x, (G x).model = face u x) (i : B I) :
    base (colTrim S T w i (t i)) ⊆ vertices (atBar G (orderR I i)).model := by
  rw [atBar,model]
  change (_ : Set Point) ⊆ {u (rep .right (Fintype.card (B I)) ((orderR I i).val+1)), u (2*(orderR I i).val),u (2*(orderR I i).val+1)}
  rw [p.near,p.far,Set.pair_comm (coords (colTrim S T w i (t i)).pivot)]
  exact Set.subset_insert _ _

#print axioms leftSteps
#print axioms rightSteps
#print axioms leftBar
#print axioms rightBar
end Strip
end TriangleTree.Crossing
