import SolverFanMoving
import SolverWingMotion

noncomputable section
namespace TriangleTree.Blade

variable {m : ℕ} {U : Type} [TopologicalSpace U] {P : U → Pose m}

theorem Moving.chord (h : Moving P) (i : ℕ) :
    Continuous fun x => (P x).rays.fan.chord i := by
  have a := (h.along (i+1)).sub (h.along i)
  have b := (h.up (i+1)).sub (h.up i)
  have c := (h.side (i+1)).sub (h.side i)
  exact (((a.mul a).add (b.mul b)).add (c.mul c)).sqrt

theorem Moving.energy (h : Moving P) (T : ℝ) (i : ℕ) :
    Continuous fun x => (P x).rays.fan.energy T i :=
  continuous_const.mul (continuous_finsetSum (Finset.range i)
    (fun j _ => (h.chord j).sub ((h.up (j+1)).sub (h.up j))))

def Pose.cost (Q : Pose m) (T g : ℝ) := Q.rays.fan.energy T m / g

theorem Moving.cost (h : Moving P) (T g : ℝ) :
    Continuous fun x => (P x).cost T g :=
  (h.energy T m).div_const g

variable {Q R : Pose m} {T g : ℝ}

theorem Pose.cost_nonneg (Q : Pose m) (t : 0 ≤ T) (p : 0 ≤ g) : 0 ≤ Q.cost T g :=
  div_nonneg (Q.rays.fan.energy_pos t m) p

theorem Rigid.energy (h : Rigid Q R) (i : ℕ) :
    Q.rays.fan.energy T i = T * (R.rays.fan.span i - Q.rays.fan.up i) := by
  rw [Fan.energy,Fan.formula,Fan.span,Fan.span,h.chords]

theorem Pose.cost_box (Q : Pose m) (t : 0 ≤ T) (p : 0 < g) (h : Q.cost T g ≤ 10000)
    (i : ℕ) (hi : i ≤ m) :
    0 ≤ Q.rays.fan.energy T i ∧ Q.rays.fan.energy T i ≤ 10000 * g :=
  ⟨Q.rays.fan.energy_pos t i,(Q.rays.fan.energy_mono t hi).trans ((div_le_iff₀ p).mp h)⟩

theorem Pose.cost_boundary (Q : Pose m) (p : 0 < g) (h : Q.cost T g = 10000) :
    Q.rays.fan.energy T m = 10000 * g := (div_eq_iff p.ne').mp h

end TriangleTree.Blade
