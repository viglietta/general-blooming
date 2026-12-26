import SolverWingLimits
import SolverFanClipSpokes
import SolverWingIncidence

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry Corner NearJoint CloseShared)
open Blade.Joint.Error (Close)
open SaddleShell (Point Placement)
open SaddleKin (coords V Side)
open Book.Attach Balance.Zigzag
open Budget (radius window toll Axis)
namespace Strip
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {g bar : Fin n → Entry a}

structure Trimmed (b : ι → Face) (C : Balance.Chain n) (d : Side) (r : ℝ)
    (g bar : Fin n → Entry a) where
  startAt : Placement
  stopAt : Placement
  v : ℕ → Point
  near : ∀ i ≤ n, Close (v i - corners C d r i) (r^100)
  levelStart : ∀ i, (g i).start = startAt
  levelEnd : ∀ i, b (g i).label = transport stopAt (g i).model
  levelHas : ∀ i k, carries i k → ∃ c : Corner, c.get (g i).model = v k
  barStart : ∀ i, (bar i).start = startAt
  barEnd : ∀ i, b (bar i).label = transport stopAt (bar i).model
  barHas : ∀ i k, k = i.val ∨ k = i.val+1 → ∃ c : Corner, c.get (bar i).model = v k

namespace Trimmed
variable (u : Trimmed b C d r g bar)
include u

theorem between {i j : Fin n} {k : ℕ} (h : k ≤ n) (x : carries i k) (y : carries j k) :
    CloseShared b (g i) (g j) (corners C d r k) (r^100) := by
  obtain ⟨c,p⟩ := u.levelHas i k x
  obtain ⟨f,q⟩ := u.levelHas j k y
  exact FanSample.Clip.pin ((u.levelStart i).trans (u.levelStart j).symm) (u.levelEnd i) (u.levelEnd j)
    (p.trans q.symm) (by rw [p]; exact u.near _ h)

theorem bar_pin (i : Fin n) {k : ℕ} (h : k = i.val ∨ k = i.val+1) :
    CloseShared b (g (station i)) (bar i) (corners C d r k) (r^100) := by
  have v : carries (station i) k := by
    rcases h with rfl|rfl
    · exact (attachment i).1
    exact (attachment i).2
  obtain ⟨c,p⟩ := u.levelHas _ _ v
  obtain ⟨f,q⟩ := u.barHas i k h
  exact FanSample.Clip.pin ((u.levelStart _).trans (u.barStart i).symm) (u.levelEnd _) (u.barEnd i)
    (p.trans q.symm) (by rw [p]; exact u.near _ (by omega))

theorem step (h : SaddleMount.Pair.Small r) (j : Cut n)
    (w : Axis r (supportAxis C d r j).d (supportAxis C d r j).o
      (corners C d r (start j)) (corners C d r (stop j))) :
    NearJoint b (g (before j)) (g (after j))
      (supportAxis C d r j).d (supportAxis C d r j).o (0,0) (window r) (toll r) := by
  obtain ⟨s,t,l⟩ := order j
  obtain ⟨⟨x,y⟩,z,k⟩ := diagonal j
  exact w.still h le_rfl ((u.levelStart _).trans (u.levelStart _).symm)
    (u.between (s.le.trans (t.le.trans l)) x y) (u.between l z k)

theorem bar_step (h : SaddleMount.Pair.Small r) (i : Fin n) {p q : V}
    (w : Axis r p q (corners C d r i.val) (corners C d r (i.val+1))) :
    NearJoint b (g (station i)) (bar i) p q (0,0) (window r) (toll r) :=
  w.still h le_rfl ((u.levelStart _).trans (u.barStart _).symm)
    (u.bar_pin i (.inl rfl)) (u.bar_pin i (.inr rfl))

#print axioms step
#print axioms bar_step
end Trimmed
end Strip
end TriangleTree.Crossing
