import SolverIndexLocal

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section

private theorem eval_slope (p : Poly) (x : ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = (derivative p).eval x ∧
      ∀ t, p.eval (x+t) = p.eval x + t*q t := by
  have bound := Nat.le_succ (natDegree p)
  have lower : natDegree (derivative p) ≤ natDegree p := derivative_bound bound
  simp_rw [eval_value lower,eval_value bound]
  exact value_slope (natDegree p) p.coeff x

private theorem smooth_value (k : ℕ) (g : ℕ → ℝ) :
    ∃ D : ℝ → ℝ, Continuous D ∧ ∀ x, ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = D x ∧
      ∀ t, value k g (x+t) = value k g x + t*q t := by
  cases k with
  | zero => exact ⟨fun _ => 0,continuous_const,fun _ =>
      ⟨fun _ => 0,continuous_const,rfl,fun _ => by simp [value]⟩⟩
  | succ k => exact ⟨_,value_cont k (diff g),value_slope k g⟩

private theorem factor_diff {a : ℝ} {n k : ℕ} {p : Poly} {g : ℕ → ℝ}
    (eq : ∀ x, p.eval x = (x-a)^(n+1) * value k g x) :
    Factor (derivative p) a n (((n+1 : ℕ) : ℝ)*value k g a) := by
  obtain ⟨D,hd,slope⟩ := smooth_value k g
  refine ⟨fun x => (x-a) * D x + ((n+1 : ℕ) : ℝ)*value k g x,
    ((continuous_id.sub continuous_const).mul hd).add (continuous_const.mul (value_cont _ _)),
    by simp,?_⟩
  intro x
  obtain ⟨q,cq,q0,shift⟩ := eval_slope p x
  obtain ⟨r,cr,r0,step⟩ := slope x
  let s := fun t => (x-a)^(n+1) * r t + Slope.power (x-a) (n+1) t * value k g (x+t)
  have cs : Continuous s :=
    (continuous_const.mul cr).add ((Slope.power_continuous _ _).mul
      ((value_cont _ _).comp (continuous_const.add continuous_id)))
  have e : q 0 = s 0 := by
    apply eq_cont cq cs
    intro t ht
    apply mul_left_cancel₀ ht.ne'
    have aux := shift t
    rw [eq,eq,show x+t-a = (x-a)+t by ring,Slope.power_eq,step] at aux
    unfold s
    rw [step]
    linarith only [aux]
  rw [← q0,e]
  simp only [s,r0,Slope.power_zero,add_zero,pow_succ]
  ring

theorem derivative_order {p : Poly} {x : ℝ} (hp : p ≠ 0) (hx : p.eval x = 0) :
    Factor (derivative p) x ((germ p x).ord-1)
      (((germ p x).ord : ℝ) * (germ p x).unit) := by
  obtain ⟨n,k,g,ne,eq⟩ := poly_split hp x
  have factor : Factor p x n (value k g x) := ⟨_,value_cont k g,rfl,eq⟩
  obtain ⟨a,b⟩ := factor.germ_eq ne
  rw [a,b]
  cases n with
  | zero => exact (ne ((factor.eq (Factor.simple _ _)).trans hx)).elim
  | succ n => exact factor_diff eq

theorem pole_derivative {p : Poly} {x : ℝ} (hp : p ≠ 0) (hx : p.eval x = 0) (w : Poly) :
    pole p (derivative p * w) x = signed (w.eval x) := by
  have h := derivative_order hp hx
  have pos := (germ_root hp x).mpr hx
  by_cases z : w.eval x = 0
  · rw [z,show signed 0 = 0 by simp [signed_eq]]
    by_cases e : w = 0
    · simp [pole,e]
    have t := (germ_root e x).mpr z
    obtain ⟨_,a⟩ := (h.mul (germ w x).factor).at_order
      (show (germ p x).ord ≤ (germ p x).ord - 1 + (germ w x).ord by omega)
    exact a.regular
  have nu := (germ p x).regular hp
  have pu : 0 < ((germ p x).ord : ℝ) := Nat.cast_pos.mpr pos
  have ne := mul_ne_zero (mul_ne_zero pu.ne' nu) z
  have lt : (germ p x).ord - 1 + 0 < (germ p x).ord := by omega
  have par : ((germ p x).ord + ((germ p x).ord - 1 + 0)) % 2 ≠ 0 := by omega
  rw [(h.mul (Factor.simple w x)).pole_eq ne p,ite_eq_left lt,turn,ite_eq_right par]
  simp only [signed_mul,signed_pos pu,mul_one,one_mul,← mul_assoc,signed_square nu]

theorem index_derivative (p w : Poly) :
    index p (derivative p * w) = ∑ x ∈ rootSet p, signed (w.eval x) := by
  by_cases hp : p = 0
  · simp [index,rootSet,hp]
  exact Finset.sum_congr rfl fun x hx => pole_derivative hp ((mem_rootSet hp x).mp hx) w

end
#print axioms derivative_order
#print axioms index_derivative
end FiniteDrawing.FiniteZero.Thom
