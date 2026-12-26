import SolverWingProductRead

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 135000

open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open SaddleKin (point coords)
open SaddleMount.DividerPose (slope)

namespace Controls
variable (D : Controls U I S T) (x : U)

open Book.Machine
structure Matches (D : Controls U I S T) (x : U) (u : Assembly I S T) : Prop where
  α : u.α = D.left.input x
  β : u.β = D.right.input x
  γ : u.γ = D.left.facing x
  δ : u.δ = D.right.facing x
  z : u.z = D.opening x
  g : u.g = D.center.side x

theorem matched : box (D.left.input x) (D.right.input x) (D.opening x) →
    0 < D.center.side x → (∀ j, 0 < D.side j x) → ∃ u, Matches D x u := by
  intro h c q
  refine ⟨⟨D.left.input x,D.right.input x,D.left.facing x,D.right.facing x,D.opening x,
    D.center.side x,D.left.angles S.pos h.1 (fun i => q (.inr (.inl i))),
    D.right.angles T.pos h.2.1 (fun j => q (.inr (.inr j))),?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨h.2.2.1,h.2.2.2,?_,c.le⟩
  rw [D.open_sine]
  exact D.center.circle (binding I S T).unit x

variable {u : Assembly I S T} (e : Matches D x u) (q : ∀ j, 0 < D.side j x)
include e q

theorem readL (i : A I) (p : V) :
    coords (D.leftFace x i p) = (u.L i).f
      ((rowTurn S i (FreeNet.readL (D.state x) i)).f (coords p)) := by
  have h : 0 ≤ (D.rows i).side x := (q (.inl (.inl i))).le
  have r₁ := (D.rows i).reconstruct h S.pos (rowOrigin S i) p
  have r₂ := D.left.expand S.pos x (incoming (orderL I) i) ((D.rows i).angle (rowOrigin S i) x p)
  have r₃ := D.center_turn x (D.left.action x (incoming (orderL I) i) ((D.rows i).angle (rowOrigin S i) x p))
  conv at r₃ => rhs; rw [r₂,r₁]
  have sig : FreeNet.readL (D.state x) i = (D.rows i).signal r x := bundle_L (fun j => (D.rows j).signal r x) (fun j => (D.cols j).signal r x) i
  rw [sig,Assembly.L,rowTurn,rotateL,rollPlace_eval,placeL_eval,e.α,e.γ,e.z,e.g]
  exact congrArg coords r₃

theorem readR (j : B I) (p : V) :
    coords (D.rightFace x j p) = (u.R j).f
      ((colTurn T j (FreeNet.readR (D.state x) j)).f (coords p)) := by
  have h : 0 ≤ (D.cols j).side x := (q (.inl (.inr j))).le
  have r₁ := (D.cols j).reconstruct h T.pos (colOrigin T j) p
  have r₂ := D.right.expand T.pos x (incoming (orderR I) j) ((D.cols j).angle (colOrigin T j) x p)
  have sig : FreeNet.readR (D.state x) j = (D.cols j).signal r x := bundle_R (fun i => (D.rows i).signal r x) (fun i => (D.cols i).signal r x) j
  rw [sig,Assembly.R,colTurn,rotateR,rollPlace_eval,placeR_eval,e.β,e.δ]
  exact congrArg coords (r₂.trans (congrArg (product (hingeTurn (rightChain (K:=I) T) .right r
    (unit r) (D.right.input x) (D.right.facing x)) (incoming (orderR I) j)) r₁))

#print axioms readL
#print axioms readR
end Controls
end TriangleTree.Crossing
