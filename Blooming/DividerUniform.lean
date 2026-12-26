import DividerSigned

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

open Real

namespace Scheme
variable {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
theorem uniform :
    ∃ e : ℝ, 0 < e ∧ ∃ η : ℝ, 0 < η ∧ ∀ σ, 0 < σ → σ ≤ e →
      Hinge.small r σ ∧ σ ≤ π/3 ∧ ∃ L : Z.Launch S, L.σ = σ ∧ L.η = η := by
  obtain ⟨R⟩ : Nonempty (Z.Route S (bent I)) := Angles.bending Z S direction
  let b : ℝ := 60*((groups I:ℝ)+1)
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨ε,he,hs⟩ := Hinge.near S.left.pos
  let e := min (min (min (min R.η ε) (π/3)) 1) (1/b)
  have h := R.pos
  have pe : 0 < e := by unfold e; positivity
  refine ⟨e,pe,R.η,R.pos,fun σ s v => ?_⟩
  have c : σ ≤ R.η ∧ σ ≤ ε ∧ σ ≤ π/3 ∧ σ ≤ 1 ∧ σ ≤ 1/b := by
    simpa only [e,le_min_iff,and_assoc] using v
  have small (i : Tile I) : 60*(Z.grade i : ℝ)*σ ≤ 1 := by
    have gi : (Z.grade i : ℝ) ≤ (groups I:ℝ)+1 := by exact_mod_cast Z.depth_bound i
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gi (by norm_num : (0:ℝ) ≤ 60)) s.le).trans
      ((le_div_iff₀ bp).mp c.2.2.2.2)
  have inc : σ ∈ Set.Ioc (0:ℝ) (π/3) := ⟨s,c.2.2.1⟩
  have initial (i : Tile I) := (Z.active_angle S inc ⟨s.le,le_rfl⟩ (Front.start_stage Z S) i).initial
  refine ⟨hs σ s c.2.1,c.2.2.1,⟨σ,R.η,h,s,initial,R.gap σ (by rw [abs_of_pos s]; exact c.1) _ R.start,
    R.gap 0 (by rw [abs_zero]; exact h.le) _ R.stop,small,c.2.2.2.1,?_⟩,rfl,rfl⟩
  intro yes
  obtain ⟨F⟩ := R.flight yes s.le
  refine ⟨⟨F.turn,F.q,R.η,h,fun u _ => F.gap c.1 u,?_,?_,?_,?_,
    Z.cont_angle S F.cont_turn F.cont,?_,F.last,F.stop,F.start,?_⟩,F.first,rfl⟩
  · rw [F.first]; exact small
  · rw [F.first]; exact c.2.2.2.1
  · rw [F.first]; exact F.bound
  · intro u _ i
    rw [F.first,F.start]
    exact Z.active_angle S inc (F.bound u) (F.stage u) i
  · rw [F.last,F.stop]; exact Z.end_angle S
  · rw [F.first]; exact s

#print axioms uniform
end Scheme
end FreeNet.Distributed.Twelve
