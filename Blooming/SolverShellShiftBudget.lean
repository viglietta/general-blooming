import SolverShellShift
import DividerMotionBuild

noncomputable section
namespace SaddleShell.DividerMotion.ShiftChain
open Real Set
set_option maxHeartbeats 450000

variable {K μ U η : ℝ}

def pick (K : ℝ) := 1 / (256*K)

theorem pick_mul (h : 1 ≤ K) : K * pick K = 1/256 := by
  have p := zero_lt_one.trans_le h
  unfold pick
  field_simp

theorem pick_small (h : 1 ≤ K) : pick K ∈ Ioo (0:ℝ) (1/100) := by
  have p := zero_lt_one.trans_le h
  exact ⟨by unfold pick; positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

theorem pick_width (h : 1 ≤ K) : K^2 * width (pick K) ≤ 1/16 := by
  have sm := pick_small h
  have a : width (pick K) ≤ (pick K)^2 :=
    pow_le_pow_of_le_one sm.1.le (by linarith [sm.2]) (by decide : 2 ≤ 10)
  calc
    _ ≤ K^2 * (pick K)^2 := mul_le_mul_of_nonneg_left a (sq_nonneg _)
    _ = (1/256:ℝ)^2 := by rw [← mul_pow,pick_mul h]
    _ ≤ _ := by norm_num

variable {p : Coeff}

theorem normalized (h : 1 ≤ K) (hp : Bounded K p) :
    1/2 ≤ K * (p.a + p.b * width (pick K)) ∧ p.a + p.b * width (pick K) ≤ 2*K := by
  have k := zero_lt_one.trans_le h
  have w : 0 ≤ width (pick K) := by unfold width; exact (pow_pos (pick_small h).1 _).le
  have small : width (pick K) ≤ 1 :=
    pow_le_one₀ (pick_small h).1.le (by linarith [(pick_small h).2])
  have ab := abs_le.mp hp.second
  constructor
  · have aux := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ab.1 w) k.le
    linarith only [hp.lower,pick_width h,aux]
  · have b := (mul_le_mul_of_nonneg_right ab.2 w).trans (mul_le_of_le_one_right k.le small)
    linarith only [hp.upper,b]

theorem free (h : 1 ≤ K) (hp : Bounded K p) :
    let t := pick K
    width t * t / 3 < p.eval t ∧ |p.eval t| ≤ 3*t^10/t ∧ tilt (p.eval t) (depth t) < π := by
  let t := pick K
  have ht : 0 < t := (pick_small h).1
  have hw : 0 < width t := pow_pos ht _
  have k := zero_lt_one.trans_le h
  let C := p.a + p.b * width t
  have lo : t/3 < C := by
    apply lt_of_mul_lt_mul_left _ k.le
    change K * (pick K / 3) < K * (p.a + p.b * width (pick K))
    linarith only [pick_mul h,(normalized h hp).1]
  have cp : 0 < C := (by positivity : (0:ℝ) < t/3).trans lo
  have bound : C*t ≤ 3 := by
    have a : C*t ≤ 2*K*t := mul_le_mul_of_nonneg_right (normalized h hp).2 ht.le
    have b : K*t = 1/256 := pick_mul h
    linarith only [a,b]
  change width t * t / 3 < width t * C ∧ |width t * C| ≤ 3*t^10/t ∧ tilt (width t*C) (depth t) < π
  refine ⟨by linarith only [mul_lt_mul_of_pos_left lo hw],?_,?_⟩
  · rw [abs_of_pos (mul_pos hw cp),le_div_iff₀ ht]
    change width t*C*t ≤ 3*width t
    linarith only [mul_le_mul_of_nonneg_left bound hw.le]
  · exact (arctan_lt_pi_div_two _).trans (half_lt_self pi_pos)

theorem thin (h : 1 ≤ K) (hp : Bounded K p) {ψ : ℝ} (gap : 1/K ≤ inset ψ 1 1) :
    let t := pick K
    depth t ^ 2 < p.eval t * inset ψ (depth t) (depth t) := by
  have k := zero_lt_one.trans_le h
  have a : 1 ≤ K * inset ψ 1 1 := by
    rw [mul_comm]
    exact (div_le_iff₀ k).mp gap
  let C := p.a + p.b * width (pick K)
  have b : 1/2 ≤ K*C := (normalized h hp).1
  have step : 1/2 ≤ K*C*(K * inset ψ 1 1) :=
    b.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1/2).trans b) a)
  have better : width (pick K) < C * inset ψ 1 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg K)
    linarith only [pick_width h,step]
  have hw : 0 < width (pick K) := pow_pos (pick_small h).1 _
  dsimp only
  rw [inset_scaling]
  change (width (pick K) ^ 2) ^ 2 < width (pick K) * C * (width (pick K) ^ 2 * inset ψ 1 1)
  linarith only [mul_lt_mul_of_pos_left better (pow_pos hw 3)]

theorem angle {A : Original} (ok : A.polygon.Margin μ) (i : A.Edge) (b : Bool) :
    μ ≤ |(A.side i).det (A.side (A.angle i b))| := by
  let C := A.polygon.namedCorners A.start ok 0
  cases b
  · exact (C.l i).angle
  · exact (C.r i).angle

theorem pair_regular {A B : Original} {J : Joint}
    (F : A.Pair B J) (b : Bool) (a : A.polygon.Margin (1/U)) (c : B.polygon.Margin (1/U)) :
    Regular U (F.transmit b) :=
  ⟨angle a F.i b,angle c F.j (F.ends b)⟩

variable {ι : Type} (R : Blueprint ι)

theorem controlled (mar : ∀ i, (R.panel i).polygon.Margin (1/U)) :
    Controlled R.offsets U := by
  rintro ⟨i,e⟩ j X h
  change R.source i e = some (j,X) at h
  rw [Blueprint.source] at h
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact pair_regular _ _ (mar _) (mar _)
  · contradiction

def budget (U : ℝ) (d : ℕ) := (8*U)^(d+1)

theorem budget_ge (u : 1 ≤ U) (d : ℕ) : U ≤ budget U d := by
  have a : U ≤ 8*U := by linarith
  exact a.trans (le_self_pow₀ (u.trans a) (Nat.succ_ne_zero _))

theorem depth_ok (h : 1 ≤ K) : 100 * pick K < 1/K := by
  rw [lt_div_iff₀ (zero_lt_one.trans_le h)]
  linarith only [pick_mul h]

theorem margin_smaller {A : Original} {m : ℝ} (ok : A.polygon.Margin m)
    (pos : 0 < μ) (le : μ ≤ m) : A.polygon.Margin μ :=
  ⟨⟨pos,le.trans_lt ok.small.2⟩,fun i => le.trans (ok.angle i),
    fun i j ne neq => le.trans (ok.strict i j ne neq)⟩

theorem good {d : ℕ} (u : 1 ≤ U) (far : 1/U ≤ η)
    (mar : ∀ i, (R.panel i).polygon.Margin (1/U))
    (gap : ∀ j, 1/U ≤ inset (R.joint j).start 1 1)
    (dep : ∀ i, (R.path i).length ≤ d) :
    R.Good (pick (budget U d)) η π := by
  let K := budget U d
  have ge : U ≤ K := budget_ge u d
  have h : 1 ≤ K := u.trans ge
  have inv : 1/K ≤ 1/U := one_div_le_one_div_of_le (zero_lt_one.trans_le u) ge
  have t : 100 * pick K < 1/U := (depth_ok h).trans_le inv
  have small := pick_small h
  have le : pick K ≤ 1/U := by linarith only [t,small.1]
  have control := controlled R mar
  have valid (i : R.Slot) : R.offsets.level i ≤ d+1 := (dep i.1).trans (Nat.le_succ _)
  have bd (i : R.Slot) : Bounded K (coeff R.offsets (d+1) i) := bounds R.offsets u control _ _
  refine ⟨small,fun i => margin_smaller (A:=R.panel i) (mar i) small.1 le,t.trans_le far,?_,?_⟩
  · intro i
    rw [formula R.offsets (valid i)]
    exact free h (bd i)
  · intro i j
    rw [formula R.offsets (valid i)]
    exact thin h (bd i) (inv.trans (gap j))

def exponent (p d : ℕ) := 8 + (3+p)*(d+1)

theorem dyadic (p d : ℕ) : pick (budget (2^p) d) = 1 / 2^exponent p d := by
  unfold exponent budget pick
  rw [pow_add (2:ℝ) 8, pow_mul (2:ℝ) (3+p) (d+1), pow_add (2:ℝ) 3]
  norm_num

theorem good_dyadic {d p : ℕ} (far : 1/2^p ≤ η)
    (mar : ∀ i, (R.panel i).polygon.Margin (1/2^p))
    (gap : ∀ j, 1/2^p ≤ inset (R.joint j).start 1 1)
    (dep : ∀ i, (R.path i).length ≤ d) :
    R.Good (1 / 2^exponent p d) η π := by
  rw [← dyadic]
  exact good R (one_le_pow₀ (by norm_num)) far mar gap dep

#print axioms controlled
#print axioms good
#print axioms good_dyadic
end SaddleShell.DividerMotion.ShiftChain
