import SolverBands
import SolverIndexFactor
import SolverPolyInputs
import SolverPolyProduct

namespace Bridge.Workspace.BandSample
open Complexity FiniteDrawing.FiniteZero Filter Topology Set
open Thom Sweep
noncomputable section

def refinePoly (q : Poly) : Poly := if natDegree q = 0 then q else q * derivative q

variable {q : Poly} {a b : ℝ} {D : ℕ}

theorem derivative_ne (nz : q ≠ 0) (d : natDegree q ≠ 0) : derivative q ≠ 0 := by
  have top : (derivative q).coeff (natDegree q - 1) ≠ 0 := by
    rw [derivative_coeff,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr d)]
    exact mul_ne_zero (lc_ne nz) (Nat.cast_ne_zero.mpr d)
  intro z
  simp [z] at top

theorem nonzero (nz : q ≠ 0) : refinePoly q ≠ 0 := by
  unfold refinePoly
  split
  · exact nz
  · exact product_ne nz (derivative_ne nz ‹_›)

theorem degree (hq : natDegree q ≤ D) : natDegree (refinePoly q) ≤ 2*D-1 := by
  unfold refinePoly
  split
  · omega
  · exact (degree_mul_le _ _).trans (by have := derivative_bound hq; omega)

theorem root (eq : q.eval a = 0) : (refinePoly q).eval a = 0 := by
  unfold refinePoly
  split
  · exact eq
  · rw [Polynomial.eval_mul,eq,zero_mul]

theorem interior (nz : q ≠ 0) (ha : q.eval a = 0) (hb : q.eval b = 0) (lt : a < b) :
    ∃ x ∈ Ioo a b, q.eval x ≠ 0 ∧ (derivative q).eval x = 0 := by
  have witness : ∃ w ∈ Ioo a b, q.eval w ≠ 0 := by
    by_contra! zero
    exact Ioo_infinite lt ((Band.roots nz).1.subset zero)
  obtain ⟨w,hw,ne⟩ := witness
  obtain ⟨x,hx,top⟩ := isCompact_Icc.exists_isMaxOn
    ⟨w,Ioo_subset_Icc_self hw⟩ ((eval_cont q).pow 2).continuousOn
  have pos : 0 < q.eval x ^ 2 := (sq_pos_of_ne_zero ne).trans_le (top (Ioo_subset_Icc_self hw))
  have nx : q.eval x ≠ 0 := by intro e; simp [e] at pos
  have ix : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx.1 (fun e => nx (e ▸ ha)),lt_of_le_of_ne hx.2 (fun e => nx (e.symm ▸ hb))⟩
  refine ⟨x,ix,nx,?_⟩
  obtain ⟨g,cg,g0,step⟩ := value_slope (natDegree q) q.coeff x
  have localMax : ∀ᶠ t in 𝓝 (0 : ℝ), q.eval (x+t)^2 ≤ q.eval x ^ 2 := by
    have c : Continuous (fun t => x+t) := continuous_const.add continuous_id
    filter_upwards [(c.tendsto 0).eventually
      (isOpen_Ioo.eventually_mem (show x+0 ∈ Ioo a b by rwa [add_zero]))] with t ht
    exact top (Ioo_subset_Icc_self ht)
  have div (t : ℝ) : q.eval (x+t) = q.eval x + t * g t := by
    rw [eval_value (Nat.le_succ _),eval_value (Nat.le_succ _),step]
  have low : natDegree (derivative q) ≤ natDegree q := derivative_bound (Nat.le_succ _)
  have eq : (derivative q).eval x = g 0 := by rw [eval_value low,g0]; rfl
  have zero : -(q.eval (x+0) + q.eval x) * g 0 = 0 := by
    apply Slope.minimum (q:=fun t => -(q.eval (x+t) + q.eval x) * g t)
      ((((eval_cont q).comp (continuous_const.add continuous_id)).add continuous_const).neg.mul cg)
    filter_upwards [localMax] with t ht
    calc
      0 ≤ q.eval x ^ 2 - q.eval (x+t)^2 := sub_nonneg.mpr ht
      _ = t * (-(q.eval (x+t) + q.eval x) * g t) := by rw [div]; ring
  rw [eq]
  apply (mul_eq_zero.mp zero).resolve_left
  rw [add_zero,← two_mul]
  exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero nx)

theorem between (nz : q ≠ 0) (ha : q.eval a = 0) (hb : q.eval b = 0) (lt : a < b) :
    ∃ x ∈ Ioo a b, q.eval x ≠ 0 ∧ (refinePoly q).eval x = 0 := by
  obtain ⟨x,hx,nx,d⟩ := interior nz ha hb lt
  have pos : natDegree q ≠ 0 := by
    intro zero
    have : q.eval a = q.eval x := by
      simp [eval_value zero.le,value]
    exact nx (this.symm.trans ha)
  refine ⟨x,hx,nx,?_⟩
  rw [refinePoly,ite_eq_right pos,Polynomial.eval_mul,d,mul_zero]

theorem sample (nz : q ≠ 0) (b : Band q) :
    ∃ x ∈ b.levels, (refinePoly q).eval x = 0 := by
  rcases b.le.eq_or_lt with eq|lt
  · exact ⟨b.lo,by simp [Band.levels,eq],root b.lo_root⟩
  obtain ⟨x,hx,_,e⟩ := between nz b.lo_root b.hi_root lt
  exact ⟨x,by simpa [Band.levels,lt] using hx,e⟩

variable {X : Type} {s : X → Word} {d : X → ℕ} {p : X → Poly}

theorem access (hp : PolyAccess s p) (hd : Short s d) (dp : ∀ x, natDegree (p x) ≤ d x) :
    PolyAccess s (fun x => refinePoly (p x)) := by
  have h : PolyAccess s (fun x => derivative (p x)) := hp.derive (Short.const s 1)
  simpa [refinePoly] using PolyAccess.cond (hp.degree hd dp).zero_bit hp (hp.mul h)

theorem effective (hp : PolyAccess s p) (hd : Short s d) (dp : ∀ x, natDegree (p x) ≤ d x)
    (nz : ∀ x, p x ≠ 0) :
    ∃ r : X → Poly, PolyAccess s r ∧ ∀ x, r x ≠ 0 ∧ natDegree (r x) ≤ 2*d x-1 ∧
      (∀ a, (p x).eval a = 0 → (r x).eval a = 0) ∧
      (∀ a b, (p x).eval a = 0 → (p x).eval b = 0 → a < b →
        ∃ y ∈ Ioo a b, (p x).eval y ≠ 0 ∧ (r x).eval y = 0) ∧
      (∀ b : Band (p x), ∃ y ∈ b.levels, (r x).eval y = 0) :=
  ⟨_,access hp hd dp,fun x => ⟨nonzero (nz x),degree (dp x),fun _ => root,
    fun _ _ => between (nz x),sample (nz x)⟩⟩

#print axioms effective

end
end Bridge.Workspace.BandSample
