import SolverSampleShellPrice
import SolverSampleShellStation
import SolverFanBallCaps

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Station

variable {U : Station μ} {x : Point}

def move (U : Station μ) := motion U.M.E U.M.K (thickness μ) U.tag

def pull (U : Station μ) (P : Point) :=
  placed (thickness μ)⁻¹ (U.M.E.readout P)

def carries (U : Station μ) (P : Point) := U.contains (U.pull P)
def leverage (U : Station μ) (P : Point) := U.arm (U.pull P)

theorem pull_base (U : Station μ) (P : Point) : U.pull (U.base P) = P := by
  rw [pull,base,U.M.E.readout_f]
  simp [placed,U.M.positive.ne']

theorem base_pull (U : Station μ) (P : Point) : U.base (U.pull P) = P := by
  rw [base,pull]
  simp [placed,U.M.positive.ne']

theorem pull_cont (U : Station μ) : Continuous U.pull := by
  have h : Continuous U.M.E.readout := U.M.E.coordinates.continuous
  exact (show Continuous (placed (thickness μ)⁻¹) by unfold placed; fun_prop).comp h

theorem pull_blend (U : Station μ) : Fill.Blend U.pull := by
  intro a b e X Y
  apply Function.LeftInverse.injective (show Function.LeftInverse U.pull U.base from U.pull_base)
  have g : Fill.Blend U.base := Block.physical_blend U.M
  rw [U.base_pull,g _ _ e,U.base_pull,U.base_pull]

theorem leverage_test (U : Station μ) : FanSample.Deck.LinearTest U.leverage := by
  intro a b e X Y
  unfold leverage
  rw [U.pull_blend a b e]
  unfold arm
  rcases U.tag with _|⟨k,i⟩
  · simp [weight]
  cases k
  · simp [weight,cross]
  simp [weight,cross]
  linarith only [e]

theorem pull_at (h : U.carries x) {u : ℝ} (d : u ∈ Set.Icc (0:ℝ) 1) :
    (U.move u).f x = U.atTime (U.pull x) u := by
  have w := Part.rotate h U.M.F.small.1 U.M.E (thickness μ) d
  exact (congrArg (U.move u).f (U.base_pull x).symm).trans w

theorem still (z : U.leverage x = 0) (h : U.carries x)
    {u : ℝ} (d : u ∈ Set.Icc (0:ℝ) 1) : (U.move u).f x = x :=
  (pull_at h d).trans ((stationary (U:=U) (P:=U.pull x) z u).trans (U.base_pull x))

theorem step_price (h : U.carries x) {u : ℝ} (d : u ∈ Set.Icc (0:ℝ) 1) :
    dist ((U.move u).f x) x ≤ price U.M.K (thickness μ) U.tag * u := by
  have y := Part.speed h U.M.F.small.1 U.M.E U.M.positive d
  change dist ((U.move u).f (U.base (U.pull x))) (U.base (U.pull x)) ≤ _ at y
  rwa [U.base_pull] at y

#print axioms leverage_test
#print axioms step_price
end Station
end TriangleTree.Book.Jacket
