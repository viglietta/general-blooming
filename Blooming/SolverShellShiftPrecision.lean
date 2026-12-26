import SolverShellShiftClear

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Real Set SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

def envelope (b a : ℕ) := 45*bits b+1+a
def precision (b a : ℕ) := (10*b + envelope b a + 1) + (a+3)

theorem precision_start (b a : ℕ) : 45*bits b + 1 ≤ precision b a := by
  unfold precision envelope
  omega

theorem precision_max (b a : ℕ) : a + 3 ≤ precision b a := by
  unfold precision
  omega

theorem axis_cap (b a : ℕ) : 2/(front b)^3 ≤ 2^envelope b a := by
  calc
    _ = (2:ℝ)^(bits b*3+1) := by
      rw [front,one_div_pow,← pow_mul,pow_succ]
      field_simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold envelope; omega)

theorem drift_exact (b a : ℕ) :
    drift b (precision b a) (2^envelope b a) = tiny (a+3) := by
  have e : (32:ℝ)^(2*b) = 2^(10*b) := by
    rw [show 10*b = 5*(2*b) by omega,pow_mul (2:ℝ) 5]
    norm_num
  unfold drift precision tiny
  rw [e,pow_add (2:ℝ) (10*b+envelope b a+1) (a+3),
    pow_succ (2:ℝ) (10*b+envelope b a),pow_add (2:ℝ) (10*b) (envelope b a)]
  field_simp

theorem eight_tiny (a : ℕ) : 8*tiny (a+3) = tiny a := by
  unfold tiny
  rw [pow_add]
  field_simp
  norm_num

variable {n : ℕ} {I : SingleCut.Instance n} {a : ℕ}
    {Z : Scheme I} {S : Scale I (front (bound I)) (lever (bound I))}

structure Nominal (R : Z.Route S (Scheme.bent I)) (a : ℕ) : Prop where
  margin : ∀ i, (Z.planar S i).polygon.Margin (tiny a)
  within : ∀ q ∈ R.K, Fits Z S (2^envelope (bound I) a) q
  clear : ∀ q ∈ R.K, Z.Gap S (tiny a) (rest I) q

theorem precise_model {R : Z.Route S (Scheme.bent I)} (h : Nominal R a) :
    let k := precision (bound I) a
    ∃ B : Model I, B.Z = Z ∧ B.r = front (bound I) ∧ B.D = lever (bound I) ∧
      B.σ = bend k ∧ B.μ = skin k (bound I+1) ∧ B.δ = π ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  let k := precision (bound I) a
  have hs : 45*bits (bound I)+1 ≤ k := precision_start _ _
  have hm : a+3 ≤ k := precision_max _ _
  have room := (admissible I).1
  apply model_for room R hs
  · intro σ hσ q hq
    exact robust_gap room (axis_cap _ a) hs hσ (tiny_anti hm) (drift_exact _ _).le
      (eight_tiny a).le (h.within q hq) (h.clear q hq)
  · intro i
    exact ShiftChain.margin_smaller (A:=Z.planar S i) (h.margin i) (tiny_pos k)
      (tiny_anti (by omega))

#print axioms axis_cap
#print axioms drift_exact
#print axioms precise_model
end FreeNet.Distributed.Twelve.ShellScale
