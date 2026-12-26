import DividerMotionOffset

noncomputable section
namespace SaddleShell.DividerMotion.ShiftChain
open EndShift
set_option maxHeartbeats 450000

structure Coeff where
  a : ℝ
  b : ℝ

def base : Coeff := ⟨1,0⟩

def ratio (X : Transmission) :=
  |X.other.det X.outgoing| / |X.hinge.det X.incoming|

def correction (X : Transmission) :=
  inset X.ψ 1 1 * (ratio X * scalar X.hinge X.incoming - scalar X.other X.outgoing)

def next (X : Transmission) (p : Coeff) : Coeff :=
  ⟨ratio X * p.a,ratio X * p.b + correction X⟩

def Coeff.eval (p : Coeff) (μ : ℝ) := width μ * (p.a + p.b * width μ)

theorem send (X : Transmission) (p : Coeff) (μ : ℝ) :
    X.send (inset X.ψ (depth μ) (depth μ)) (p.eval μ) = (next X p).eval μ := by
  rw [inset_scaling]
  simp only [Transmission.send,adjust,EndShift.run,depth,Coeff.eval,next,correction,ratio]
  ring

variable {ι : Type*} (R : Prescriptions ι)

def coeff : ℕ → ι → Coeff
  | 0, _ => base
  | k+1, i =>
    match R.source i with
    | none => base
    | some (j,X) => next X (coeff k j)

theorem formula {i : ι} {k : ℕ} (size : R.level i ≤ k) (μ : ℝ) :
    R.shift i μ = (coeff R k i).eval μ := by
  induction k generalizing i with
  | zero =>
    cases h : R.source i with
    | none => simp [R.unprescribed h,coeff,base,Coeff.eval]
    | some a =>
      rcases a with ⟨j,X⟩
      have := R.down i j X h
      omega
  | succ k ih =>
    cases h : R.source i with
    | none => simp [R.unprescribed h,coeff,h,base,Coeff.eval]
    | some a =>
      rcases a with ⟨j,X⟩
      have := R.down i j X h
      rw [R.transmitted h,ih (i:=j) (by omega),send,coeff,h]

structure Regular (U : ℝ) (X : Transmission) : Prop where
  parent : 1/U ≤ |X.hinge.det X.incoming|
  child : 1/U ≤ |X.other.det X.outgoing|

variable {X : Transmission} {U : ℝ}

theorem ratio_pos (X : Transmission) : 0 < ratio X :=
  div_pos (abs_pos.mpr X.childAngle) (abs_pos.mpr X.parentAngle)

theorem ratio_bounds (hU : 1 ≤ U) (reg : Regular U X) :
    1 ≤ U * ratio X ∧ ratio X ≤ U := by
  have pos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have den := abs_pos.mpr X.parentAngle
  have child := (div_le_iff₀ pos).mp reg.child
  have parent := (div_le_iff₀ pos).mp reg.parent
  unfold ratio
  rw [← mul_div_assoc,le_div_iff₀ den,div_le_iff₀ den]
  constructor
  · linarith only [child,Side.det_bound X.hinge X.incoming]
  · linarith only [parent,Side.det_bound X.other X.outgoing]

theorem correction_bound (hU : 1 ≤ U) (reg : Regular U X) :
    |correction X| ≤ 4*U := by
  have r := (ratio_bounds hU reg).2
  have s := ratio_pos X
  obtain ⟨a,b⟩ := X.initial.size (t:=1) zero_lt_one
  have top : |inset X.ψ 1 1| ≤ 2 := by
    rw [abs_of_pos a]
    nlinarith
  rw [correction,abs_mul]
  have inner : |ratio X * scalar X.hinge X.incoming - scalar X.other X.outgoing| ≤ U+1 := by
    apply (abs_sub _ _).trans
    apply add_le_add _ (unit_scalar _ _)
    rw [abs_mul,abs_of_pos s]
    exact (mul_le_of_le_one_right s.le (unit_scalar _ _)).trans r
  exact (mul_le_mul top inner (abs_nonneg _) (by norm_num)).trans (by linarith)

structure Bounded (K : ℝ) (p : Coeff) : Prop where
  pos : 0 < p.a
  lower : 1 ≤ K * p.a
  upper : p.a ≤ K
  second : |p.b| ≤ K

theorem base_bound {K : ℝ} (hp : 1 ≤ K) : Bounded K base := by
  refine ⟨zero_lt_one,?_,hp,?_⟩
  · simpa [base] using hp
  · simpa [base] using (zero_le_one.trans hp)

theorem next_bound {K : ℝ} {p : Coeff} (hp : Bounded K p) (hk : 1 ≤ K)
    (hU : 1 ≤ U) (reg : Regular U X) :
    Bounded (K * (8*U)) (next X p) := by
  have s := ratio_pos X
  have uk : U ≤ U * K := le_mul_of_one_le_right (zero_le_one.trans hU) hk
  obtain ⟨l,r⟩ := ratio_bounds hU reg
  refine ⟨mul_pos s hp.pos,?_,?_,?_⟩
  · change 1 ≤ K * (8*U) * (ratio X * p.a)
    have q := one_le_mul_of_one_le_of_one_le hp.lower l
    linarith only [q]
  · change ratio X * p.a ≤ K * (8*U)
    have q := mul_le_mul r hp.upper hp.pos.le (zero_le_one.trans hU)
    linarith only [q,uk,hU]
  · change |ratio X * p.b + correction X| ≤ K * (8*U)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos s]
    have q := mul_le_mul r hp.second (abs_nonneg _) (zero_le_one.trans hU)
    linarith only [q,uk,hU,correction_bound hU reg]

def Controlled (U : ℝ) : Prop := ∀ i j X, R.source i = some (j,X) → Regular U X

theorem bounds (hU : 1 ≤ U) (reg : Controlled R U) (k : ℕ) (i : ι) :
    Bounded ((8*U)^k) (coeff R k i) := by
  have a : 1 ≤ 8*U := by linarith
  induction k generalizing i with
  | zero => exact base_bound (one_le_pow₀ a)
  | succ k ih =>
    cases h : R.source i with
    | none =>
      rw [coeff,h]
      exact base_bound (one_le_pow₀ a)
    | some v =>
      rcases v with ⟨j,X⟩
      rw [coeff,h,pow_succ]
      exact next_bound (ih j) (one_le_pow₀ a) hU (reg _ _ _ h)

#print axioms formula
#print axioms bounds
end SaddleShell.DividerMotion.ShiftChain
