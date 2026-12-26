import SolverWingSheet

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Balance.Zigzag Book.Attach
open SaddleShell (Placement Point)
open Blade.Joint (Corner Entry)
open SaddleKin (V Side coords)
namespace Strip
variable {n : ℕ}

def triangle (v : ℕ → Point) (k : Cut n) : Face :=
  ⟨v (tip k),v (start k),v (stop k)⟩

def level (H : Face) (v : ℕ → Point) (j : Fin n) : Face :=
  if z : j.val = 0 then H else triangle v (n:=n) ⟨j.val-1,by omega⟩

theorem hub_level (H : Face) (v : ℕ → Point) (h : 0 < n) :
    level H v (root h) = H :=
  dite_eq_left rfl

theorem triangle_level (H : Face) (v : ℕ → Point) (k : Cut n) :
    level H v (after k) = triangle v k := by
  rw [level,dite_eq_right (show (after k).val ≠ 0 from Nat.succ_ne_zero k.val)]
  rfl

theorem at_level {H : Face} {v : ℕ → Point} {j : Fin n} {k : ℕ}
    (a : H.apex = v 0) (b : ∃ c : Corner, c.get H = v n)
    (h : carries j k) :
    ∃ c : Corner, c.get (level H v j) = v k := by
  rcases h with ⟨p,rfl|rfl⟩|⟨i,rfl,rfl|rfl|rfl⟩
  · rw [level,dite_eq_left p]
    exact ⟨.apex,a⟩
  · rw [level,dite_eq_left p]
    exact b
  · rw [triangle_level]
    exact ⟨.lo,rfl⟩
  · rw [triangle_level]
    exact ⟨.apex,rfl⟩
  rw [triangle_level]
  exact ⟨.hi,rfl⟩

variable {ι : Type} {a b : ι → Face} {C : Balance.Chain n} {d : Side} {r : ℝ}

def corners (C : Balance.Chain n) (d : Side) (r : ℝ) (p : ℕ) := coords (vertex C d r p)

def build (H : Face) (p : H.apex = corners C d r 0)
    (q : ∃ c : Corner, c.get H = corners C d r n) (P Q : Placement)
    (g : Fin n → Entry a)
    (first : ∀ i, (g i).start = P)
    (last : ∀ i, b (g i).label = transport Q (g i).model)
    (atFace : ∀ i, (g i).model = level H (corners C d r) i) :
    Sheet b C d r g where
  start := P
  stop := Q
  folded := first
  flat := last
  corner i t h := by
    rw [atFace]
    exact at_level p q h

#print axioms build
end Strip
end TriangleTree.Crossing
