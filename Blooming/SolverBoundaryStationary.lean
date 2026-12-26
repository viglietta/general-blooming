import SolverBoundaryPerturb
import SolverUniform
import SolverDerivative

namespace FiniteDrawing.FiniteZero.Boundary
open Filter Topology Set Metric
noncomputable section

variable {P ι : Type} [Fintype ι]
    (F : P → (ι → ℝ) → ℝ) (d : ℕ) (g : P → (ι → ℝ) → ι → ℝ)

def Partials : Prop :=
  ∀ p x i, ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = g p x i ∧
    ∀ u, F p (Slope.axis i x u) = F p x + u * q u

def weight (d : ℕ) : ℝ := ((2*d+2 : ℕ) : ℝ)

theorem weight_pos (d : ℕ) : 0 < weight d := Nat.cast_pos.mpr (by omega)

def System (p : P) (t : ℝ) (x : ι → ℝ) (y : ℝ) : Prop :=
  0 < t ∧ (∀ i, x i ^ (2*d+1) = -t * g p x i) ∧
    y ^ (2*d+1) = t * (weight d * F p x - ∑ i, x i * g p x i)

omit [Fintype ι] in
theorem syntax_partials (f : LeanCanny.ETR.Term) (v : P → (ι → ℝ) → ℕ → ℝ)
    (slot : ι → ℕ)
    (commute : ∀ p x i u, v p (Slope.axis i x u) = Slope.axis (slot i) (v p x) u) :
    Partials (fun p x => f.eval (v p x))
      (fun p x i => (Diff.term (slot i) f).eval (v p x)) := by
  intro p x i
  obtain ⟨q,hq,ev,eq⟩ := Diff.divided (slot i) f (v p x)
  exact ⟨q,hq,ev,fun u => by simp only [commute,eq]⟩

theorem event_equations (grad : Partials F g) {p : P} {ε c : ℝ}
    (h : (p,ε) ∈ events F d c) :
    let t := (weight d * ε)⁻¹
    0 < t ∧ ∃ x, (∀ i, x i ^ (2*d+1) = -t * g p x i) ∧
      c = t * (weight d * F p x - ∑ i, x i * g p x i) := by
  obtain ⟨he,x,eq,least⟩ := h
  change 0 < ε at he
  change F p x + ε * penalty d x = c * ε at eq
  have st : (ε,x) ∈ stationary d (F p) := ⟨he,least⟩
  let t := (weight d * ε)⁻¹
  have coord (i) : x i ^ (2*d+1) = -t * g p x i := by
    obtain ⟨q,hq,ev,e⟩ := grad p x i
    have a := critical_axis st i hq e
    change ε * x i ^ (2*d+1) = -(weight d)⁻¹ * q 0 at a
    apply mul_left_cancel₀ he.ne'
    rw [a,ev]
    unfold t
    rw [mul_inv_rev,← mul_assoc ε,mul_neg,← mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
  have cost : penalty d x = -t * ∑ i, x i * g p x i := by
    rw [penalty,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ,coord]
    ring
  refine ⟨inv_pos.mpr (mul_pos (weight_pos d) he),x,coord,?_⟩
  apply mul_left_cancel₀ he.ne'
  rw [mul_comm ε c,← eq,cost]
  have cancel : ε * t * weight d = 1 := by
    rw [mul_right_comm,mul_comm ε]
    exact mul_inv_cancel₀ (mul_pos (weight_pos d) he).ne'
  change F p x + ε * (-t * ∑ i, x i * g p x i) =
    ε * (t * (weight d * F p x - ∑ i, x i * g p x i))
  rw [← mul_assoc ε t,mul_sub,← mul_assoc (ε*t),cancel,one_mul]
  ring

theorem event_system (grad : Partials F g) {p : P} {ε y : ℝ}
    (h : (p,ε) ∈ events F d (y ^ (2*d+1))) :
    ∃ x, System F d g p (weight d * ε)⁻¹ x y := by
  obtain ⟨pos,x,hx,eq⟩ := event_equations F d g grad h
  exact ⟨x,pos,hx,eq⟩

#print axioms syntax_partials
#print axioms event_system

end
end FiniteDrawing.FiniteZero.Boundary
