import SolverBookField
import SolverBookFixture

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {r : ℝ} {i j : ℕ} {L R : Twelve.Rail r} {b : Box} {P Q : V}

theorem penalty (L R : Twelve.Rail r) (b : Box) (a : Band) (x : ℝ) :
    (model L R b).penalty a x = fee r a x := by
  change r^20 / 4 * a.dist (r^24) x - r^20*r^24/32 = _
  rw [fee,← pow_add]

theorem prepare
    (l : Front.Sound .left L) (h : Front.Sound .right R)
    (x : L.i = center i) (y : R.i = center j)
    (p : (P.y,P.z) ∈ Front.Panel L) (q : (Q.x,Q.z) ∈ Front.Panel R)
    (hi : (sndBand b).hi ≤ 4)
    (a : Field .left r i j (sndBand b) (b=none) P)
    (c : Field .right r j i (fstBand b) (b=none) Q) :
    Prepared L R b (P.y,P.z) (Q.x,Q.z) := by
  let D := model L R b
  have e : D.h + D.l * (P.y-D.j) = support r i j P.y := by
    change r^20*(R.i^2-L.i^2)+2*r^20*R.i*(P.y-R.i) = _
    rw [x,y]
    rfl
  have f : D.h - D.k * (Q.x-D.i) = -support r j i Q.x := by
    change r^20*(R.i^2-L.i^2)-2*r^20*L.i*(Q.x-L.i) = _
    rw [x,y,support,Attach.tangent]
    unfold center
    ring
  have a' : Charge r (sndBand b) (b=none) (P.y-center j)
      (P.z-support r i j P.y) := a
  have c' : Charge r (fstBand b) (b=none) (Q.x-center i)
      (-Q.z-support r j i Q.x) := c
  refine ⟨l,h,p,q,hi,?_,?_,?_,?_⟩
  · change D.h + D.l*(P.y-D.j) + (model L R b).penalty (sndBand b) (P.y-R.i) ≤ P.z
    rw [e,penalty,y]
    linarith only [a'.1]
  · change Q.z ≤ D.h - D.k*(Q.x-D.i) - (model L R b).penalty (fstBand b) (Q.x-L.i)
    rw [f,penalty,x]
    linarith only [c'.1]
  · intro g
    change D.h + D.l*(P.y-D.j) + r^46 ≤ P.z
    rw [e]
    linarith only [a'.2 g]
  intro g
  change Q.z ≤ D.h - D.k*(Q.x-D.i) - r^46
  rw [f]
  linarith only [c'.2 g]

#print axioms prepare
end TriangleTree.Book.Clear
