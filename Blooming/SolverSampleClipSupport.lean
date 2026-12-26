import SolverSampleLocks
import SolverSampleClipBlade

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Clip
open Deck (Pt)
variable {d : Side} {A B C P : V} {i a K k : ℝ} {m : ℕ}

open Book.Attach
open Deck (edge foot stations)
open Junction (track opposite image value)

variable {n N j : ℕ} {r : ℝ}

theorem old_line (W : Balance.Chain n) (d : Side) (s : 0 < r) (h : j < n)
    (v : Deck.beyond W d r P) {z : Pt}
    (u : z ∈ convexHull ℝ (insert (coords P) (stations W d r))) :
    0 ≤ -Deck.chord W d r j (j+1) z ∧
      (-Deck.chord W d r j (j+1) z = 0 → z ∈ convexHull ℝ (edge W d r j)) := by
  have a := Deck.constrained
    (Deck.negative (Deck.chord_linear W d (r:=r) (i:=j) (j:=j+1)))
    (s:=insert (coords P) (stations W d r)) (t:=edge W d r j) (by
      rintro y (e|⟨k,l,rfl⟩)
      · rw [e]
        have b := neg_pos.mpr (Deck.back W d s v (Nat.lt_succ_self j) h)
        exact ⟨b.le,fun e => (b.ne' e).elim⟩
      exact Deck.outer_closed W d s (Nat.lt_succ_self j) h l (by omega)
        (t:=edge W d r j) (.inl rfl) (.inr rfl)) u
  exact ⟨a.1,fun e => convexHull_mono Set.inter_subset_right (a.2 e)⟩

theorem at_edge (W : Balance.Chain n) (d : Side) (s : 0 < r) (h : j < n)
    (v : Deck.beyond W d r P) {z : Pt} {L R : Set Pt}
    (u : L ⊆ convexHull ℝ (insert (coords P) (stations W d r)))
    (w : ∀ y ∈ L, y ∈ convexHull ℝ (edge W d r j) → y ∈ R)
    (a : z ∈ convexHull ℝ L) (b : z ∈ convexHull ℝ (edge W d r j)) :
    z ∈ convexHull ℝ (L ∩ R) := by
  have f := Deck.constrained
    (Deck.negative (Deck.chord_linear W d (r:=r) (i:=j) (j:=j+1))) (s:=L) (t:=R)
    (fun y k => ⟨(old_line W d s h v (u k)).1,
      fun e => w y k ((old_line W d s h v (u k)).2 e)⟩) a
  have g := Deck.nonneg (Deck.chord_linear W d (r:=r) (i:=j) (j:=j+1)) (s:=edge W d r j) (by
    rintro y (rfl|e)
    · exact (Deck.first_zero W d).ge
    rw [show y = coords (vertex W d r (j+1)) from e]
    exact (Deck.last_zero W d).ge) b
  exact f.2 (le_antisymm (neg_nonpos.mpr g) f.1)

variable {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : FreeNet.Distributed.Twelve.Space r n)
    (H : Incidence F N) (T : FreeNet.Distributed.Twelve.Space r N) (d : Side) (h : j < n)
    {x : ℝ} {L R : Set Pt}

include h
theorem support (p : Junction.Surface (track G S d) d r j P)
    (a : -(r^10) ≤ 2*x) (b : x ≤ flat d r j (value (track G S d) r j))
    (u : L ⊆ convexHull ℝ (insert (foot (track H T (opposite d)) (opposite d) r)
      (stations (track G S d) d r)))
    (w : ∀ y ∈ L, y ∈ convexHull ℝ (edge (track G S d) d r j) → y ∈ R)
    (v : coords (image G S d j x P) ∈ convexHull ℝ L) :
    image G S d j x P = P ∧ coords P ∈ convexHull ℝ (L ∩ R) := by
  have z := convexHull_min u (convex_convexHull ℝ _) v
  obtain ⟨e,k⟩ := Deck.same_support d G S H T h p a b (Set.Subset.rfl) z
  rw [e] at v
  exact ⟨e,at_edge _ d S.pos h (Deck.other d G S H T (Deck.other_ne d)) u w v
    (convexHull_mono Set.inter_subset_right k)⟩

#print axioms support

end Clip
end TriangleTree.FanSample
