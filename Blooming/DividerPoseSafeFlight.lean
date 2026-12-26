import DividerPoseSafeAction

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

namespace Scheme.Route

def early (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (2*t)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

def late (t : ℝ) := max 0 (min 1 (2-2*t))

theorem early_cont : Continuous early := by unfold early; fun_prop
theorem late_cont : Continuous late := by unfold late; fun_prop

theorem order (t : ℝ) : late t = 1 ∨ early t = 1 := by
  rcases le_total t (1/2) with h|h
  · left
    unfold late
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  · right
    apply Subtype.ext
    change max (0:ℝ) (min 1 (2*t)) = 1
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]

variable {Z S} {A : ℝ → Angles I} (R : Z.Route S A)

structure Flight (σ : ℝ) where
  q : ℝ → Blade I → ℝ
  turn : ℝ → ℝ
  cont : Continuous q
  cont_turn : Continuous turn
  start : q 0 = Front.dial r (home I)
  stop : q 1 = Front.finish Z S
  first : turn 0 = σ
  last : turn 1 = 0
  order : ∀ t, turn t = σ ∨ q t = Front.finish Z S
  bound : ∀ t, 0 ≤ turn t ∧ turn t ≤ σ
  mem : ∀ t, q t ∈ R.K

theorem flight (yes : I.canReverse) {σ : ℝ} (p : 0 ≤ σ) :
    Nonempty (R.Flight σ) := by
  obtain ⟨q,hq⟩ := R.path yes
  refine ⟨⟨q ∘ early,fun t => σ * late t,q.continuous.comp early_cont,
    continuous_const.mul late_cont,?_,?_,?_,?_,?_,?_,fun t => hq _⟩⟩
  · exact (congrArg q (show early 0 = 0 by apply Subtype.ext; norm_num [early])).trans q.source
  · exact (congrArg q (show early 1 = 1 by apply Subtype.ext; norm_num [early])).trans q.target
  · norm_num [late]
  · norm_num [late]
  · intro t
    rcases order t with h|h
    · exact .inl (by rw [h,mul_one])
    exact .inr ((congrArg q h).trans q.target)
  · intro t
    exact ⟨mul_nonneg p (le_max_left _ _),mul_le_of_le_one_right p
      (max_le zero_le_one (min_le_left _ _))⟩

variable {R} {σ : ℝ} (F : R.Flight σ)

theorem Flight.stage (t : ℝ) : Front.Stage Z S (F.q t) := R.stage _ (F.mem t)

theorem Flight.gap (h : σ ≤ R.η) (t : ℝ) : Z.Gap S R.η (A (F.turn t)) (F.q t) :=
  R.gap _ (by rw [abs_of_nonneg (F.bound t).1]; exact (F.bound t).2.trans h) _ (F.mem t)

#print axioms flight
#print axioms Flight.gap
end Scheme.Route
end FreeNet.Distributed.Twelve
