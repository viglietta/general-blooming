import SolverShellShiftModel

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Real Set SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

variable {k b : ℕ}

theorem tiny_le_one (k : ℕ) : tiny k ≤ 1 := by
  exact (tiny_anti (Nat.zero_le k)).trans (by norm_num [tiny])

theorem bend_le (k : ℕ) : bend k ≤ 4*tiny k := by
  have p := tiny_pos k
  have a := arctan_pos.mpr p
  have b := (arctan_le_arctan_iff.mpr (tiny_le_one k)).trans_eq arctan_one
  have s := sin_arctan_pos.mpr p
  have h := abs_sin_sub_le_abs_sin_pow_three
    (show |arctan (tiny k)| ≤ 1 by rw [abs_of_pos a]; linarith only [b,pi_le_four])
  rw [abs_of_pos s] at h
  have e := (neg_le_abs _).trans
    (h.trans (pow_le_of_le_one s.le (sin_le_one _) (by decide)))
  have g : sin (arctan (tiny k)) ≤ tiny k := by
    rw [sin_arctan]
    apply div_le_self p.le
    exact sqrt_one.symm.trans_le (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  unfold bend
  linarith only [e,g]

theorem sine_le (k : ℕ) : sin (bend k) ≤ 2*tiny k := by
  rw [(bend_pair k).2]
  exact div_le_self (mul_nonneg (by norm_num) (tiny_pos k).le) (le_add_of_nonneg_right (sq_nonneg _))

theorem bend_interval (hk : 3 ≤ k) : bend k ≤ 1 ∧ bend k ≤ π/3 := by
  have h := (bend_le k).trans (mul_le_mul_of_nonneg_left (tiny_anti hk) (by norm_num))
  have u : tiny 3 = 1/8 := by norm_num [tiny]
  constructor <;> linarith only [h,u,two_le_pi]

theorem small_sine (hk : 45 * bits b + 1 ≤ k) : 2*tiny k ≤ (front b)^45 := by
  refine (mul_le_mul_of_nonneg_left (tiny_anti hk) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [front,one_div_pow,← pow_mul,Nat.mul_comm (bits b) 45,tiny,pow_succ]
  exact le_of_eq (by field_simp)

theorem enough (hk : 45 * bits b + 1 ≤ k) : b + 9 ≤ k := by
  unfold bits at hk
  nlinarith

theorem gentle (hk : 45 * bits b + 1 ≤ k) {σ : ℝ} (u : σ ∈ Icc (0:ℝ) (bend k)) :
    |sin σ| ≤ 2*tiny k ∧ Hinge.small (front b) σ := by
  obtain ⟨a,c⟩ := u
  have h := (bend_interval (show 3 ≤ k by have := enough hk; omega)).2
  have e : |sin σ| ≤ 2*tiny k := by
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi a (by linarith only [h,c,pi_pos]))]
    exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [a,pi_pos])
      (by linarith only [h,pi_pos]) c).trans (sine_le k)
  exact ⟨e,e.trans (small_sine hk),
    cos_nonneg_of_mem_Icc ⟨by linarith only [a,pi_pos],by linarith only [h,c,pi_pos]⟩⟩

theorem shallow_enough {m : ℕ} (hm : m ≤ b) (hk : b + 8 ≤ k) :
    60 * (m:ℝ) * bend k ≤ 1 := by
  have e : (m:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hm.trans (Nat.lt_two_pow_self (n:=b)).le
  have h := (bend_le k).trans (mul_le_mul_of_nonneg_left (tiny_anti hk) (by norm_num))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num))
    h (bend_pos k).le (by positivity)).trans ?_
  rw [tiny,pow_add (2:ℝ) b 8]
  field_simp
  norm_num

variable {n : ℕ} {I : SingleCut.Instance n} {D : ℝ}
    {Z : Scheme I} {S : Scale I (front (bound I)) D}

theorem build_launch (R : Z.Route S (Scheme.bent I)) (hk : 45 * bits (bound I) + 1 ≤ k)
    (g : ∀ σ ∈ Icc (0:ℝ) (bend k), ∀ q ∈ R.K, Z.Gap S (tiny k) (Scheme.bent I σ) q) :
    ∃ L : Z.Launch S, L.σ = bend k ∧ L.η = tiny k := by
  have v := enough hk
  obtain ⟨m,l⟩ := bend_interval (show 3 ≤ k by omega)
  have p := bend_pos k
  have h := tiny_pos k
  have small (i : Tile I) : 60*(Z.grade i : ℝ)*bend k ≤ 1 := by
    exact shallow_enough ((Z.depth_bound i).trans (Nat.succ_le_succ (dimensions I).2.2)) (by omega)
  have inc : bend k ∈ Ioc (0:ℝ) (π/3) := ⟨p,l⟩
  have initial (i : Tile I) :=
    (Z.active_angle S inc ⟨p.le,le_rfl⟩ (Front.start_stage Z S) i).initial
  refine ⟨⟨bend k,tiny k,h,p,initial,g _ ⟨p.le,le_rfl⟩ _ R.start,
    g _ ⟨le_rfl,p.le⟩ _ R.stop,small,m,?_⟩,rfl,rfl⟩
  intro yes
  obtain ⟨F⟩ := R.flight yes p.le
  refine ⟨⟨F.turn,F.q,tiny k,h,fun u _ => g _ (F.bound u) _ (F.mem u),?_,?_,?_,?_,
    Z.cont_angle S F.cont_turn F.cont,?_,F.last,F.stop,F.start,?_⟩,F.first,rfl⟩
  · rw [F.first]; exact small
  · rw [F.first]; exact m
  · rw [F.first]; exact F.bound
  · intro u _ i
    rw [F.first,F.start]
    exact Z.active_angle S inc (F.bound u) (F.stage u) i
  · rw [F.last,F.stop]; exact Z.end_angle S
  · rw [F.first]; exact p

theorem model_for (room : RoomFor I D) (R : Z.Route S (Scheme.bent I)) (hk : 45 * bits (bound I) + 1 ≤ k)
    (g : ∀ σ ∈ Icc (0:ℝ) (bend k), ∀ q ∈ R.K, Z.Gap S (tiny k) (Scheme.bent I σ) q)
    (mar : ∀ i, (Z.planar S i).polygon.Margin (tiny k)) :
    ∃ B : Model I, B.Z = Z ∧ B.r = front (bound I) ∧ B.D = D ∧ B.σ = bend k ∧
      B.μ = skin k (bound I+1) ∧ B.δ = π ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  obtain ⟨L,e,v⟩ := build_launch R hk g
  have h := enough hk
  exact model_at room L e (by omega) (gentle hk ⟨(bend_pos k).le,le_rfl⟩).2
    (bend_interval (by omega)).2 v.symm.le mar

#print axioms gentle
#print axioms shallow_enough
#print axioms build_launch
#print axioms model_for
end FreeNet.Distributed.Twelve.ShellScale
