import DividerMotionBloom
import EndMatch

noncomputable section
namespace SaddleShell.DividerMotion
open Real Set Filter Topology

def width (μ : ℝ) := μ^10
def depth (μ : ℝ) := width μ ^ 2

structure Profile where
  coeff : ℝ → ℝ
  cont : Continuous coeff
  pos : 0 < coeff 0

def Profile.value (C : Profile) (μ : ℝ) := width μ * C.coeff μ
def baseWidth : Profile := ⟨fun _ => 1,continuous_const,zero_lt_one⟩

theorem base_value (μ : ℝ) : baseWidth.value μ = width μ := mul_one _

structure Transmission where
  hinge : Side
  incoming : Side
  other : Side
  outgoing : Side
  parentAngle : hinge.det incoming ≠ 0
  childAngle : other.det outgoing ≠ 0
  ψ : ℝ
  initial : Initial ψ

namespace Transmission
variable (X : Transmission)

def send (D s : ℝ) := EndShift.adjust X.other X.outgoing D
  (EndShift.run X.hinge X.incoming D s)

def pass (C : Profile) : Profile where
  coeff μ := X.send (width μ * inset X.ψ 1 1) (C.coeff μ)
  cont := by
    have hc := C.cont
    unfold send EndShift.adjust EndShift.run width
    fun_prop
  pos := by
    simp only [send,width,EndShift.adjust,EndShift.run,zero_pow (by decide : 10 ≠ 0),
      zero_mul,add_zero,sub_zero]
    exact mul_pos (div_pos C.pos (abs_pos.mpr X.parentAngle)) (abs_pos.mpr X.childAngle)

theorem value (C : Profile) (μ : ℝ) :
    (X.pass C).value μ =
      X.send (inset X.ψ (depth μ) (depth μ)) (C.value μ) := by
  simp only [pass,Profile.value,send,EndShift.adjust,EndShift.run,inset,depth]
  ring

end Transmission

structure Prescriptions (ι : Type*) where
  level : ι → ℕ
  source : ι → Option (ι × Transmission)
  down : ∀ i j X, source i = some (j,X) → level j < level i

namespace Prescriptions
variable {ι : Type*} (R : Prescriptions ι)

def profile (i : ι) : Profile :=
  match _h : R.source i with
  | none => baseWidth
  | some (j,X) => X.pass (profile j)
termination_by R.level i
decreasing_by exact R.down i j X _h

def shift (i : ι) (μ : ℝ) := (R.profile i).value μ

theorem unprescribed {i : ι} (h : R.source i = none) (μ : ℝ) :
    R.shift i μ = width μ := by
  rw [shift,profile,h]
  exact base_value _

theorem transmitted {i j : ι} {X : Transmission}
    (h : R.source i = some (j,X)) (μ : ℝ) :
    R.shift i μ = X.send (inset X.ψ (depth μ) (depth μ)) (R.shift j μ) := by
  rw [shift,profile,h]
  exact X.value _ _

end Prescriptions

variable {ψ : ℝ}

theorem inset_scaling (ψ μ : ℝ) :
    inset ψ (depth μ) (depth μ) = depth μ * inset ψ 1 1 := by
  unfold inset
  ring

theorem Profile.bounded (C : Profile) :
    ∀ᶠ μ in 𝓝 (0:ℝ), 0 < μ →
      width μ * μ / 3 < C.value μ ∧ |C.value μ| ≤ 3*μ^10/μ := by
  have hl : Continuous (fun μ : ℝ => μ/3) := by fun_prop
  have hu : Continuous (fun μ => C.coeff μ * μ) := C.cont.mul continuous_id
  have h1 := hl.continuousAt.eventually_lt C.cont.continuousAt
    (x₀ := (0:ℝ)) (by simpa using C.pos)
  have h2 := hu.continuousAt.eventually_lt (continuousAt_const (y := (3:ℝ)))
    (x₀ := (0:ℝ)) (by norm_num)
  filter_upwards [h1,h2] with μ h k hp
  have hw : 0 < width μ := by unfold width; positivity
  have hc : 0 < C.coeff μ := lt_trans (by positivity) h
  unfold value
  rw [abs_of_pos (mul_pos hw hc),le_div_iff₀ hp]
  exact ⟨by linarith [mul_lt_mul_of_pos_left h hw],by
    change width μ * C.coeff μ * μ ≤ 3*width μ
    linarith [mul_lt_mul_of_pos_left k hw]⟩

theorem Profile.clear (C : Profile) (hψ : Initial ψ) :
    ∀ᶠ μ in 𝓝 (0:ℝ), 0 < μ →
      depth μ ^ 2 < C.value μ * inset ψ (depth μ) (depth μ) := by
  have hc : Continuous (fun μ => C.coeff μ * inset ψ 1 1) := C.cont.mul continuous_const
  have hw : Continuous width := by unfold width; fun_prop
  have h := hw.continuousAt.eventually_lt hc.continuousAt
    (x₀ := (0:ℝ)) (by simpa [width] using mul_pos C.pos (hψ.size zero_lt_one).1)
  filter_upwards [h] with μ hμ hp
  rw [inset_scaling]
  have hm : 0 < width μ ^ 3 := by unfold width; positivity
  unfold depth value
  linarith only [mul_lt_mul_of_pos_left hμ hm]

theorem Profile.flat (C : Profile) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ μ in 𝓝 (0:ℝ), 0 < μ → tilt (C.value μ) (depth μ) < δ := by
  have hw : Continuous width := by unfold width; fun_prop
  have hc : ContinuousAt (fun μ => arctan (width μ / C.coeff μ)) 0 :=
    continuous_arctan.continuousAt.comp (hw.continuousAt.div C.cont.continuousAt C.pos.ne')
  have h := hc.eventually_lt (continuousAt_const (y := δ)) (by simpa [width] using hd)
  filter_upwards [h] with μ hμ hp
  have hn : width μ ≠ 0 := by unfold width; positivity
  rw [tilt,value,depth,sq,mul_div_mul_left _ _ hn]
  exact hμ

theorem Prescriptions.all_small {ι κ : Type*} [Finite ι] [Finite κ]
    (R : Prescriptions ι) (ψ : κ → ℝ) (h : ∀ j, Initial (ψ j)) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ μ ∈ Ioo (0:ℝ) (1/100), 100*μ < η ∧
      (∀ i, width μ * μ / 3 < R.shift i μ ∧ |R.shift i μ| ≤ 3*μ^10/μ ∧
        tilt (R.shift i μ) (depth μ) < δ) ∧
      (∀ i j, depth μ ^ 2 < R.shift i μ * inset (ψ j) (depth μ) (depth μ)) := by
  have h1 := eventually_all.mpr (fun i => (R.profile i).bounded)
  have h2 := eventually_all.mpr (fun i => (R.profile i).flat hδ)
  have h3 := eventually_all.mpr (fun i =>
    eventually_all.mpr (fun j => (R.profile i).clear (h j)))
  have h4 : ∀ᶠ μ : ℝ in 𝓝 0, μ < 1/100 ∧ 100*μ < η := by
    have hc : Continuous (fun μ : ℝ => 100*μ) := by fun_prop
    exact (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)).and
      (hc.continuousAt.eventually_lt (continuousAt_const (y := η)) (by simpa using hη))
  have h5 := ((h1.and h2).and (h3.and h4)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨μ,⟨⟨b,f⟩,c,hl,hs⟩,hp⟩ := (h5.and self_mem_nhdsWithin).exists
  exact ⟨μ,⟨hp,hl⟩,hs,fun i => ⟨(b i hp).1,(b i hp).2,f i hp⟩,fun i j => c i j hp⟩

#print axioms Prescriptions.transmitted
#print axioms Prescriptions.all_small
end SaddleShell.DividerMotion
