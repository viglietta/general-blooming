import SolverHeight
import SolverBitHeight
import SolverRootSize

noncomputable section
namespace FiniteDrawing.FiniteZero.Minimum
open Filter Set Topology Slope
open scoped Classical
set_option maxHeartbeats 500000

variable {ι : Type} {d H m : ℕ} {F : (ι → ℝ) → ℝ}

theorem zero : IDegree (ι:=ι) 0 0 (fun _ => (0:ℝ)) := by
  simpa using (IDegree.const (ι:=ι) 0)

theorem one : IDegree (ι:=ι) 0 1 (fun _ => (1:ℝ)) := by
  simpa using (IDegree.const (ι:=ι) 1)

theorem neg (h : IDegree d H F) : IDegree d H (fun x => -F x) := by
  simpa using (IDegree.const (-1)).mul h

theorem divided_int (h : IDegree d H F) (i : ι) :
    ∃ q : (ι → ℝ) → ℝ → ℝ, IDegree d (d*H) (fun x => q x 0) ∧
      (∀ x, Continuous (q x)) ∧ ∀ x t, F (axis i x t) = F x + t * q x t := by
  induction h with
  | const a =>
    exact ⟨fun _ _ => 0,zero.raise le_rfl (Nat.zero_le _),fun _ => continuous_const,fun _ _ => by simp⟩
  | coord j =>
    refine ⟨fun _ _ => if j = i then 1 else 0,
      ?_,fun _ => continuous_const,?_⟩
    · by_cases e : j = i
      · simp only [ite_eq_left e]
        exact one.raise (by decide) (by decide)
      · simp only [ite_eq_right e]
        exact zero.raise (by decide) (by decide)
    intro x t
    by_cases e : j = i <;> simp [axis,e]
  | raise _ le b ih =>
    obtain ⟨q,dq,cq,eq⟩ := ih
    exact ⟨q,dq.raise le (Nat.mul_le_mul le b),cq,eq⟩
  | add _ _ hf hg =>
    obtain ⟨p,dp,cp,ep⟩ := hf
    obtain ⟨q,dq,cq,eq⟩ := hg
    refine ⟨fun x t => p x t + q x t,(dp.add dq).raise le_rfl (by rw [Nat.mul_add]),fun x => (cp x).add (cq x),?_⟩
    intro x t
    simp only [ep,eq]
    ring
  | @mul n m a b f g df dg hf hg =>
    obtain ⟨p,dp,cp,ep⟩ := hf
    obtain ⟨q,dq,cq,eq⟩ := hg
    refine ⟨fun x t => p x t * (g x + t * q x t) + f x * q x t,?_,?_,?_⟩
    · simp only [zero_mul,add_zero]
      exact ((dp.mul dg).add (df.mul dq)).raise le_rfl (by exact le_of_eq (by ring))
    · intro x
      exact ((cp x).mul (continuous_const.add (continuous_id.mul (cq x)))).add
        (continuous_const.mul (cq x))
    · intro x t
      simp only [ep,eq]
      ring

variable [Fintype ι]

theorem normalized (h : IDegree d (2^m) F) (w : ℝ) {y : ι → ℝ}
    (lim : ((0:ℝ),y) ∈ closure (stationary d (fun z => F z + w))) :
    ∃ f : ι → (ι → ℝ) → ℝ, (∀ i, IDegree (2*d) (2^(d+m)) (f i)) ∧
      y ∈ rootLimits (2*d) f := by
  choose q dq cq eq using divided_int h
  let c := ((2*d+2 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  let f (i : ι) (x : ι → ℝ) := -q i x 0
  let φ (p : ℝ × (ι → ℝ)) := (c*p.1,p.2)
  have cf : Continuous φ := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have sub : MapsTo φ (stationary d (fun z => F z + w)) (roots (2*d) f) := by
    rintro ⟨ε,x⟩ a
    exact ⟨mul_pos hc a.1,fun i => by
      have u := critical_axis a i (cq i x) (by intro t; rw [eq]; ring)
      change ε*(x i)^(2*d+1) = -(c⁻¹)*q i x 0 at u
      change c*ε*(x i)^(2*d+1) = -q i x 0
      rw [mul_assoc,u,← mul_assoc,mul_neg,mul_inv_cancel₀ hc.ne',neg_one_mul]⟩
  refine ⟨f,fun i => (neg (dq i)).raise (by omega) ?_,?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have t := sub.closure cf lim
  simp only [φ,mul_zero] at t
  exact t

def bits (n d m : ℕ) := bitBound ((2*d+1)^n) (d+m) + 1

theorem min_coordinate (h : IDegree d (2^m) F) {x : ι → ℝ} (least : ∀ z, F x ≤ F z)
    (i : ι) (positive : ∀ y, F y = F x → 0 < y i) :
    ∃ y, F y = F x ∧ 1/(2:ℝ)^bits (Fintype.card ι) d m ≤ y i := by
  have g : Degree d (fun z => F z + -F x) :=
    h.real.add ((Degree.const _).raise (Nat.zero_le _))
  obtain ⟨y,hy,lim⟩ := perturb g (fun z => by linarith only [least z]) x (by ring)
  have e : F y = F x := by
    have eq : F y + -F x = 0 := hy.target_mem
    linarith only [eq]
  obtain ⟨f,ok,r⟩ := normalized h (-F x) lim
  obtain ⟨c,nz,bd,eq⟩ := height_eliminant ok Nat.one_le_two_pow i
  have p := positive y e
  have t := inv_root_height c nz (fun j => (bd j).trans (coeff_bits _ _)) (eq y r) p.ne'
  let k := bitBound ((2*d+1)^Fintype.card ι) (d+m)
  rw [abs_of_pos (inv_pos.mpr p),Nat.cast_pow,Nat.cast_ofNat] at t
  have u : (y i)⁻¹ ≤ (2:ℝ)^k + 1 := t
  refine ⟨y,e,?_⟩
  rw [bits,one_div]
  exact inv_le_of_inv_le₀ p (u.trans (by
    change (2:ℝ)^k + 1 ≤ 2^(k+1)
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]))

#print axioms divided_int
#print axioms normalized
#print axioms min_coordinate
end FiniteDrawing.FiniteZero.Minimum
