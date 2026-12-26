import SolverShellScale
import SolverShellShiftBudget
import DividerUniform

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Real Set Filter SaddleShell SaddleShell.DividerMotion
open scoped Classical Topology
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

def tiny (k : ℕ) : ℝ := 1 / 2^k
def bend (k : ℕ) := 2 * arctan (tiny k)
def skin (k d : ℕ) := tiny (ShiftChain.exponent k d)

theorem tiny_pos (k : ℕ) : 0 < tiny k := by unfold tiny; positivity

theorem tiny_anti : Antitone tiny := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem bend_pos (k : ℕ) : 0 < bend k :=
  mul_pos (by norm_num) (arctan_pos.mpr (tiny_pos k))

theorem bend_pair (k : ℕ) :
    cos (bend k) = (1 - (tiny k)^2) / (1 + (tiny k)^2) ∧
    sin (bend k) = 2 * tiny k / (1 + (tiny k)^2) := by
  rw [bend, cos_two_mul, sin_two_mul, cos_sq_arctan, sin_arctan, cos_arctan]
  have h : 0 < 1 + (tiny k)^2 := by positivity
  constructor
  · field_simp
    ring
  · rw [mul_assoc, div_mul_div_comm, mul_self_sqrt h.le]
    ring

theorem hinge_inset (k : ℕ) : inset (π-bend k) 1 1 = tiny k := by
  have hp := tiny_pos k
  have h : 0 < 1 + (tiny k)^2 := by positivity
  rw [inset,cos_pi_sub,sin_pi_sub,(bend_pair k).1,(bend_pair k).2]
  field_simp
  ring

private theorem blade_gap {k : ℕ} {ψ : ℝ} (hk : 1 ≤ k) (h : ψ ∈ Icc (4*π/9) (5*π/9)) :
    tiny k ≤ inset ψ 1 1 := by
  have lo := (inset_bounds (b:=1) zero_lt_one ⟨le_rfl,by norm_num⟩ ⟨le_rfl,by norm_num⟩ h).1
  exact (tiny_anti hk).trans ((show tiny 1 ≤ 4/5*1 by norm_num [tiny]).trans lo.le)

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} {k : ℕ}

theorem angle_gap (Z : Scheme I) (S : Scale I r D) (hk : 1 ≤ k) (i : Tile I) :
    tiny k ≤ inset (Z.angle S (bend k) (Front.dial r (home I)) i) 1 1 := by
  rcases i with p|l|j
  · exact (hinge_inset k).symm.le
  · exact blade_gap hk
      ((Front.soundL Z S l).initial (Front.small_dial S.left.toSmall (Front.home_clear I) (.inl l)))
  · exact blade_gap hk
      ((Front.soundR Z S j).initial (Front.small_dial S.left.toSmall (Front.home_clear I) (.inr j)))

variable {Z : Scheme I} {S : Scale I r D}

theorem good_shell (L : Z.Launch S) (T : L.Track) (e : L.σ = bend k) (hk : 1 ≤ k)
    (far : tiny k ≤ L.η) (mar : ∀ i, (Z.planar S i).polygon.Margin (tiny k)) :
    T.A.build.Good (skin k (bound I+1)) L.η π := by
  apply ShiftChain.good_dyadic (p:=k) (d:=bound I+1) T.A.build far mar
  · intro i
    change tiny k ≤ inset (T.A.get i).start 1 1
    rw [T.start,e]
    exact angle_gap Z S hk i
  · intro i
    exact (Scheme.Joints.SameStart.length T.A i).trans_le
      ((Z.depth_bound i).trans (Nat.succ_le_succ (dimensions I).2.2))

theorem model_at (room : RoomFor I D) (L : Z.Launch S) (e : L.σ = bend k) (hk : 1 ≤ k)
    (sm : Hinge.small r (bend k)) (limit : bend k ≤ π/3)
    (far : tiny k ≤ L.η) (mar : ∀ i, (Z.planar S i).polygon.Margin (tiny k)) :
    ∃ B : Model I, B.Z = Z ∧ B.r = r ∧ B.D = D ∧ B.σ = bend k ∧
      B.μ = skin k (bound I+1) ∧ B.δ = π ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  obtain ⟨T⟩ := L.track
  have g := good_shell L T e hk far mar
  have sz := e.trans_le limit
  let B : Model I := ⟨Z,r,D,room,S,L.σ,e.symm ▸ sm,T.A,T.initial,skin k (bound I+1),
    L.η,π,g,T.start_safe sz,T.finish_safe sz,T.landing⟩
  have ok : B.Faithful := T.bloom g
  refine ⟨B,rfl,rfl,rfl,e,rfl,rfl,ok,fun rule => ?_⟩
  exact (B.canonical_iff rule).symm.trans (B.iff ok rule)

theorem tiny_lim : Tendsto tiny atTop (𝓝 0) := by
  have e : tiny = fun k : ℕ => ((1:ℝ)/2)^k := by
    funext k
    rw [tiny,one_div_pow]
  rw [e]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem bend_lim : Tendsto bend atTop (𝓝 0) := by
  have h := (continuous_arctan.continuousAt.tendsto.comp tiny_lim).const_mul (2:ℝ)
  rw [arctan_zero,mul_zero] at h
  exact h

theorem eventually_margin (Z : Scheme I) (S : Scale I r D) :
    ∀ᶠ k in atTop, ∀ i, (Z.planar S i).polygon.Margin (tiny k) := by
  apply eventually_all.mpr
  intro i
  obtain ⟨δ,p,q⟩ := (Z.planar S i).polygon.tolerance
  filter_upwards [tiny_lim.eventually (ge_mem_nhds p)] with k h
  exact q _ ⟨tiny_pos k,h⟩

theorem eventual_model (Z : Scheme I) :
    ∀ᶠ k in atTop, ∃ B : Model I, B.Z = Z ∧ B.r = front (bound I) ∧
      B.D = lever (bound I) ∧ B.σ = bend k ∧ B.μ = skin k (bound I+1) ∧
      B.δ = π ∧ B.Faithful ∧ ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  have S := (admissible I).2
  obtain ⟨ε,he,η,hη,u⟩ := Z.uniform S
  filter_upwards [eventually_ge_atTop 1,bend_lim.eventually (ge_mem_nhds he),
    tiny_lim.eventually (ge_mem_nhds hη),eventually_margin Z S] with k hk b t mar
  obtain ⟨sm,limit,L,e,v⟩ := u _ (bend_pos k) b
  exact model_at (admissible I).1 L e hk sm limit (v.symm ▸ t) mar

#print axioms hinge_inset
#print axioms good_shell
#print axioms model_at
#print axioms eventual_model
end FreeNet.Distributed.Twelve.ShellScale
