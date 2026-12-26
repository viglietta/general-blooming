import SolverWingGain
import SolverWingSites
import SolverWingFitted
import SolverWingSurvey
import SolverWingWitness

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleMount.DividerPose
open SaddleShell (Placement)
open FanSample (center)
open Scale

namespace MotionData
variable {r H : ℝ} (m : MotionData r H) (p : Profile) (t : ℝ)

def loss := mean ((t-p.low)/(p.high-p.low)) m.f m.g

theorem nonnegative (h : p.Covers t) :
    0 ≤ m.loss p t ∧ m.loss p t ≤ 20000*r^44 := by
  have a : 0 < p.high-p.low := by linarith only [h.1,h.2]
  exact mean_bounds (div_nonneg (by linarith only [h.1]) a.le)
    ((div_le_one a).mpr (by linarith only [h.2])) m.low m.high m.start m.finish

theorem terminal {u f : ℝ} (a : p.Terminal) (b : p.Short) (d : 1 ≤ u)
    (e : m.g = u*(f*r^44)) (s : 0 < r) :
    ∃ j, 0 ≤ j ∧ m.loss p t / r^44 = gain t u j f := by
  obtain ⟨l,k⟩ := Profile.full_length a b
  have h : 0 < u := by linarith only [d]
  have q : 0 < r^44 := pow_pos s 44
  refine ⟨m.f/(u*r^44),div_nonneg m.low (mul_pos h q).le,?_⟩
  rw [loss,l,k,e]
  unfold mean gain weight
  field_simp
  ring

#print axioms terminal
end MotionData

namespace Station
variable {E : Type} [Fintype E] {n : ℕ} (s : Station E n)
    {t Z H a B σ u l ε : ℝ} (k : s.p.Covers t) (p : 0 < Z)
    (m : MotionData s.r H)

theorem loss_eq :
    m.amount ((s.setup k p).window (s.positive k p)) = m.loss s.p t := by
  rw [MotionData.amount,Chart.fraction]
  rfl

theorem test (v : |a| ≤ 4) (b : Site s.r (center s.j) B t)
    (q : Tolerance s.r H Z ε) (g : 32 ≤ H) (w : 2*σ ≤ s.r^44)
    (d : |Z*l| ≤ 30000*s.r^44) :
    (s.setup k p).Test m (s.positive k p) a B σ u l ε :=
  ⟨s.place k p v b,q,g,w,d,s.aperture k p q.lower q.upper d⟩

def posed (k : s.p.Covers t) (p : 0 < Z) (m : MotionData s.r H) (a : ℝ) (b : Bool) (P : Placement) : Face :=
  (s.setup k p).moving m a b P

theorem independent {t' Z' : ℝ} (k' : s.p.Covers t') (p' : 0 < Z')
    (a : ℝ) (b : Bool) (P : Placement) :
    s.posed k p m a b P = s.posed k' p' m a b P := rfl

#print axioms test
#print axioms independent
end Station
end TriangleTree.Crossing
