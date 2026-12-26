import SolverSampleWorld
import SolverSampleOrder
import SolverSampleDrive

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach
variable {r : ℝ} {m n i u N : ℕ} {P R : V}
    {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n) (T : Space r N)
    (d : Side) (h : i < n) (L : FanSample.Strip u) (ok : ∀ j, Fits (L.profile j))
    (cap : ∀ j, L.station j < N) (len : m+1 = 2*u)

namespace Junction
variable {j : ℕ}

theorem baseline (r : ℝ) (C : Balance.Chain n) (i : ℕ) (y : ℝ) :
    C.atTime i (-(r^40)*y) = line (C.line i) (value C r i) y := by
  simp only [Balance.Chain.atTime,line,value,Book.Attach.reach,div_eq_mul_inv,one_mul,inv_inv]
  ring

theorem trace (p : Surface (track G S d) d r i P) (x : ℝ) :
    let B := rail G S d h
    let W := image G S d i x P
    Trace (track G S d) i r (countAt d r W) (d.X W) (level r W) (level r P)
      (Front.gap d B x) (ratio (Front.axis d B) (Front.rate d B) x) := by
  intro B W
  have u := from_plane (B:=B) d p.on_plane
  obtain ⟨a,b⟩ := (valid G S d h).kinematics (d.Y P,P.z) x
  rw [Front.move,← u] at a b
  refine ⟨project G S d h p x,?_,?_⟩
  · rw [countAt,baseline r]
    exact (congrArg (r^3 * ·) a).trans (mul_assoc _ _ _).symm
  exact (congrArg (r^3 * ·) b).trans (mul_assoc _ _ _).symm

theorem recover (C : Balance.Chain n) (s : SaddleMount.Pair.Small r)
    (y : countAt d r P = C.time i) (x : d.X P = C.place i) (z : level r P = 0) :
    P = vertex C d r i := by
  have l : d.Y P = travel r (C.time i) := by
    apply mul_left_cancel₀ (pow_pos s.pos 40).ne'
    rw [travel_scaled s]
    unfold countAt at y
    linarith only [y]
  have b := (mul_eq_zero.mp z).resolve_left (pow_pos s.pos 3).ne'
  unfold Front.depth Q at b
  cases d <;> simp only [Side.X,Side.Y] at l x <;> ext <;>
    simp only [vertex,lift,← x,← l] <;> linarith only [b]

include h in
theorem same_family (l : j < i) (p : Surface (track G S d) d r i P)
    (q : Surface (track G S d) d r j R) {x y : ℝ}
    (s : -(r^10) ≤ 2*x)
    (e : x ≤ flat d r i (value (track G S d) r i))
    (phase : 2*|y| ≤ r^10 ∨ x = flat d r i (value (track G S d) r i))
    (touch : image G S d i x P = image G S d j y R) :
    i = j+1 ∧ image G S d i x P = vertex (track G S d) d r i := by
  have k := Nat.lt_trans l h
  have a := trace G S d h p x
  have b := trace G S d k q y
  dsimp only at a b
  rw [← touch] at b
  have c := schedule (valid G S d h) (valid G S d k) s e (u:=y) phase
  have w := pitch G S (sign d) (by omega : j+1 < n)
  obtain ⟨eq,along,place,zero⟩ := unique S.toSmall l h w c a b
  exact ⟨eq,recover d _ S.toSmall along place zero⟩

#print axioms same_family
end Junction

end TriangleTree.FanSample
