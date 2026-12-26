import SolverFanPlanLevels
import SolverFanClipJoint

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 390000
set_option maxRecDepth 4096

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
namespace Plan
variable {m : ℕ} {C : Chain m} {δ : ℝ} {P : Plan a b J W cost}
    {root : Entry a} {l : List J} {addr : Fin (m+1) → ι}

structure Run (P : Plan a b J W cost) (δ : ℝ) (root : Entry a) (l : List J)
    (C : Chain m) (addr : Fin (m+1) → ι) where
  item : Fin (m+1) → Panel a J
  fits : ∀ k, P.Fits δ (addr k) (item k)
  showIn : ∀ v : P.Display δ, (∀ k, v.item (addr k) = some (item k)) →
    Fan v root l C addr

open FanSample (Chart cyclic)
open FanSample.Clip (Interval Moved blade spoke foot tip_line)
open Crossing.Budget
variable {r ε : ℝ}

private theorem wide (h : SaddleMount.Pair.Small r) {N : ℝ} (n : N ≤ 2/r) :
    radius r + (2*N+1)*radius r ≤ window r := by
  have p := h.pos
  have q : 0 < radius r := by unfold radius; positivity
  apply le_trans (b:=radius r+(2*(2/r)+1)*radius r)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [n]) q.le) _
  unfold radius window
  field_simp
  linarith only [h.drop 2 0,h.drop 3 0]

private theorem afford (h : SaddleMount.Pair.Small r) {N : ℝ} (n : N ≤ 2/r)
    (a : ε ≤ r^100+r^100) : ε + N*toll r ≤ r^47 := by
  have p := h.pos
  have z := mul_le_mul_of_nonneg_right n (pow_pos p 55).le
  rw [show 2/r*r^55 = 2*r^54 by field_simp] at z
  unfold toll
  linarith only [z,a,h.drop 100 47,h.drop 54 47,pow_pos p 47]

def Run.near {D : Chart m} {P : Plan a b J (window r) (toll r)}
    (small : SaddleMount.Pair.Small r) (limit : ε ≤ r^100+r^100)
    (leaf : Fin (m+1) → Entry a) (lab : ∀ k, (leaf k).label = addr k)
    (model : ∀ k, Crossing.Faithful ε (D.chain.face k) (leaf k).model)
    (first : Itinerary P.before P.after root l (leaf 0)) (u : Fin m → J)
    (left : ∀ k, P.before (u k) = leaf k.castSucc)
    (right : ∀ k, P.after (u k) = leaf k.succ)
    (axis : ∀ k, P.d (u k) = spoke D k) (apex : ∀ k, P.o (u k) = D.apex)
    (flat : ∀ k, P.z (u k) = (0,0))
    (orig : ∀ i, Close (coords (P.o i)) (radius r))
    (rad : ∀ k (c : Corner), Close (c.get (D.chain.face k)) (radius r))
    (length : (l.length:ℝ) + m ≤ 2/r) :
    Run P (r^47) root l D.chain addr where
  item k := ⟨root,toLevel l u k,D.chain.face k⟩
  fits k := by
    have t : ((toLevel l u k).length:ℝ) ≤ 2/r := by
      rw [levels,Nat.cast_add]
      exact (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) _).trans length
    refine ⟨D.chain.proper k,leaf k,radius r,radius r,ε,lab k,
      walk (P := P) (site := leaf) (u := u) first left right k,orig,
      wide small t,rad k,model k,afford small t limit⟩
  showIn v seen := by
    refine from_spokes u seen flat ?_ ?_
    · intro k
      rw [axis,apex]
      exact ⟨0,(foot D k).symm⟩
    intro k
    rw [axis,apex]
    exact ⟨1,(D.chain.joined k).trans (tip_line D k).symm⟩

#print axioms Run.near
end Plan
end TriangleTree.Blade.Joint
