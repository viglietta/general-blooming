import SolverSampleFence

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {n i j k : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ}

def det (d : Side) (a b c : V) : ℝ := d.base (projected a b c)
def chord (r : ℝ) (i j : ℕ) (p : Pt) :=
  det d (vertex C d r i) (vertex C d r j) (SaddleKin.point p)

theorem chord_linear : LinearTest (chord C d r i j) := by
  intro a b e p q
  let x := vertex C d r i
  let y := vertex C d r j
  change det d x y (SaddleKin.point (a • p + b • q)) =
    a * det d x y (SaddleKin.point p) + b * det d x y (SaddleKin.point q)
  cases d <;> simp only [det,Side.base,projected,cross,sub,SaddleKin.point,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      linarith only [congrArg (· * (x.x*y.y-x.y*y.x)) e]

theorem exchange (a b p : V) : det d a b p = -det d a p b := by
  cases d <;> simp only [det,Side.base,projected,cross,sub] <;> ring

theorem cycle (a b p : V) : det d a b p = det d p a b := by
  cases d <;> simp only [det,Side.base,projected,cross,sub] <;> ring

theorem first_zero : chord C d r i j (coords (vertex C d r i)) = 0 := by
  change det d (vertex C d r i) (vertex C d r j) (vertex C d r i) = 0
  cases d <;> simp [det,Side.base,projected,cross,sub]

theorem last_zero : chord C d r i j (coords (vertex C d r j)) = 0 := by
  change det d (vertex C d r i) (vertex C d r j) (vertex C d r j) = 0
  cases d <;> simp [det,Side.base,projected,cross,sub] <;> ring

theorem inner (p : 0 < r) (a : i < k) (b : k < j) (c : j ≤ n) :
    0 < chord C d r i j (coords (vertex C d r k)) := by
  change 0 < det d (vertex C d r i) (vertex C d r j) (vertex C d r k)
  rw [exchange,neg_pos]
  exact turns C d p a b c

theorem outer (p : 0 < r) (a : i < j) (b : j ≤ n) (c : k ≤ n)
    (l : k < i ∨ j < k) : chord C d r i j (coords (vertex C d r k)) < 0 := by
  rcases l with l|l
  · change det d (vertex C d r i) (vertex C d r j) (vertex C d r k) < 0
    rw [cycle]
    exact turns C d p l a b
  exact turns C d p a l c

theorem outer_closed (p : 0 < r) (a : i < j) (b : j ≤ n) (c : k ≤ n)
    (l : k ≤ i ∨ j ≤ k) {t : Set Pt}
    (u : coords (vertex C d r i) ∈ t) (v : coords (vertex C d r j) ∈ t) :
    let q := coords (vertex C d r k)
    0 ≤ -chord C d r i j q ∧ (-(chord C d r i j q) = 0 → q ∈ t) := by
  by_cases f : k = i
  · subst k
    exact ⟨neg_nonneg.mpr (first_zero C d).le,fun _ => u⟩
  by_cases g : k = j
  · subst k
    exact ⟨neg_nonneg.mpr (last_zero C d).le,fun _ => v⟩
  have w := neg_pos.mpr (outer C d p a b c (by omega))
  exact ⟨w.le,fun e => (w.ne' e).elim⟩

#print axioms chord_linear
#print axioms outer_closed

end Deck
end TriangleTree.FanSample
