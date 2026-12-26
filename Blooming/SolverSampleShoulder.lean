import SolverSampleWingGuard
import SolverSampleOriented

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {n N i j : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ}

theorem place_le (a : i < j) (b : j ≤ n) :
    d.X (vertex C d r j) ≤ d.X (vertex C d r i) := by
  obtain ⟨u,v⟩ := C.chord a b
  have l := mul_le_mul_of_nonneg_left (C.increasing a b).le (C.chord_bounds a b).1
  have w : C.place j ≤ C.place i := by linarith only [u,v,l]
  cases d <;> exact w

theorem det_eq (a b q : V) :
    det d a b q = (d.X b-d.X a)*(d.Y q-d.Y a)-(d.Y b-d.Y a)*(d.X q-d.X a) := by
  cases d <;> simp only [det,projected,cross,sub,Side.base,Side.X,Side.Y]
  ring

def beyond (r : ℝ) (q : V) :=
  d.X q < d.X (vertex C d r n) ∧ d.Y (vertex C d r 0) < d.Y q

variable {q : V}
theorem back (s : 0 < r) (e : beyond C d r q) (a : i < j) (b : j ≤ n) :
    chord C d r i j (coords q) < 0 := by
  have l := e.1.trans_le (foot_le C d r (a.le.trans b))
  have u : d.Y (vertex C d r i) < d.Y q := by
    rcases (Nat.zero_le i).eq_or_lt with f|f
    · rw [← f]; exact e.2
    exact (strict C d s f (a.le.trans b)).trans e.2
  change det d (vertex C d r i) (vertex C d r j) q < 0
  rw [det_eq]
  exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (place_le C d a b))
    (sub_nonneg.mpr u.le)).trans_lt (mul_pos_of_neg_of_neg (sub_neg.mpr (strict C d s a b))
      (sub_neg.mpr l)))

variable {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : Space r n)
    (H : Incidence F N) (T : Space r N)
    {d' : Side} (ne : d ≠ d')

include ne in
theorem other : beyond (G.track S (sign d)) d r (vertex (H.track T (sign d')) d' r N) := by
  have h := farX d G S (H.track T (sign d')) ne (has_foot _ d' r)
  have k := farX d' H T (G.track S (sign d)) (Ne.symm ne)
    (z:=coords (vertex (G.track S (sign d)) d r 0)) ⟨0,Nat.zero_le _,rfl⟩
  constructor
  · have e : d.X (vertex (G.track S (sign d)) d r n) = (G.track S (sign d)).place n := by
      cases d <;> rfl
    rw [e]
    exact sub_neg.mp h
  have e : d.Y = d'.X := by
    cases d <;> cases d' <;> first | rfl | exact (ne rfl).elim
  rw [e]
  have u : d'.X (vertex (H.track T (sign d')) d' r N) = (H.track T (sign d')).place N := by
    cases d' <;> rfl
  rw [u]
  exact sub_neg.mp k

def crown (r : ℝ) (q : V) := vertices (hub (vertex C d r n) q (vertex C d r 0))

theorem crown_eq (q : V) :
    crown C d r q = {coords (vertex C d r 0),foot C d r,coords q} := rfl

theorem crown_rev (q : V) :
    crown C d r q = vertices (hub q (vertex C d r n) (vertex C d r 0)) := by
  simp only [crown,vertices,hub]
  rw [Set.pair_comm]

#print axioms other
#print axioms back

end Deck
end TriangleTree.FanSample
