import SolverPolar
import SolverPolarAccess
import SolverRationalSign

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

open Complexity LeanCanny.ETR
open Bridge.Emit (ones)
open scoped Classical

def safe (p : Poly) := if p = 0 then (1 : Poly) else p

theorem safe_nonzero (p : Poly) : safe p ≠ 0 := by
  by_cases h : p = 0 <;> simp [safe,h]

theorem safe_degree {p : Poly} {n : ℕ} (b : natDegree p ≤ n) : natDegree (safe p) ≤ n := by
  have one := (mono_exact 0 (one_ne_zero : (1 : ℝ) ≠ 0)).eq
  rw [Polynomial.monomial_zero_one] at one
  unfold safe
  split <;> omega

theorem safe_space {X : Type} {s : X → Word} {P : X → Poly} {n : X → ℕ}
    (hp : PolyAccess s P) (hn : Short s n) (bound : ∀ x, natDegree (P x) ≤ n x) :
    PolyAccess s (fun x => safe (P x)) := by
  have test := (hp.sign (hp.degree hn bound)).eq_bit (ExactInt.const s 0)
  have h (p : Poly) : signed (p.coeff (natDegree p)) = 0 ↔ p = 0 := by
    by_cases z : p = 0
    · simp [z,signed_eq]
    have ne : p.coeff (natDegree p) ≠ 0 := lc_ne z
    simp only [signed_eq,z,ne,ite_false]
    split <;> simp
  simpa only [decide_eq_true_eq,h,safe] using PolyAccess.cond test (PolyAccess.one s) hp

def count (k M N : ℕ) : ℕ := (M+N+1)^k * (N+1) * SignHash.width N

def rootId (N a : ℕ) := a % SignHash.width N
def orderId (N a : ℕ) := (a / SignHash.width N) % (N+1)
def site (k M N a : ℕ) := a / SignHash.width N / (N+1) % ((M+N+1)^k)

def point (k M N : ℕ) (c : Table) (a i : ℕ) : ℝ :=
  let v := site k M N a
  let r := orderId N a
  let P := safe (poly k M N c r v)
  let y := rootAt N P.coeff (rootId N a)
  (numerator k M N c r v i).eval y / (poly k M N c (r+1) v).eval y

theorem numerator_outside (k M N : ℕ) (c : Table) (r v i : ℕ) (hi : k ≤ i) (y : ℝ) :
    (numerator k M N c r v i).eval y = 0 := by
  have z (b : ℕ) : integralNeg k M (M+N) v c i b = 0 := by
    rw [integralNeg,sum_eq_zero,neg_zero]
    intro u hu
    have h : u < (M+1)^i :=
      (mem_range.mp hu).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
    simp [digits,Radix.get,Nat.div_eq_of_lt h]
  rw [numerator,fromCoeffs_value]
  simp [Thom.value,intDiff,z]

theorem point_outside (k M N : ℕ) (c : Table) (a i : ℕ) (hi : k ≤ i) :
    point k M N c a i = 0 := by
  simp only [point,numerator_outside k M N c _ _ i hi,zero_div]

theorem combine {k M N r v j : ℕ} (hr : r < N) (hv : v < (M+N+1)^k)
    (hj : j < SignHash.width N) : ∃ a < count k M N, orderId N a = r ∧
      site k M N a = v ∧ rootId N a = j := by
  let t := v*(N+1)+r
  have bt : t < (M+N+1)^k * (N+1) := by
    apply lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_lt hr) (v*(N+1)))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hv
  have div : (t * SignHash.width N + j) / SignHash.width N = t := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,zero_add]
  refine ⟨t * SignHash.width N + j,?_,?_,?_,?_⟩
  · apply lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ bt
  · rw [orderId,div]
    exact (Nat.mul_add_mod_self_right v (N+1) r).trans (Nat.mod_eq_of_lt (by omega))
  · rw [site,div]
    unfold t
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt (by omega),
      zero_add,Nat.mod_eq_of_lt hv]
  · rw [rootId,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]

theorem regular {k M N : ℕ} {c : Table} {r v : ℕ} (hr : r < N) (y : ℝ)
    (h : H k M N c (r+1) (grid (M+N) v) y ≠ 0) : poly k M N c r v ≠ 0 := by
  intro z
  obtain ⟨q,cq,eq,step⟩ := measured_axis k M N c r hr (grid (M+N) v) y
  apply h
  rw [← eq]
  apply Slope.minimum cq
  apply Filter.Eventually.of_forall
  intro t
  have e := step t
  rw [← poly_eval,← poly_eval,z] at e
  simp only [Polynomial.eval_zero,zero_add] at e
  exact e.le

theorem covers (k M N : ℕ) (c : Table) (x : ℕ → ℝ)
    (ne : ∃ u < (M+1)^k, ∃ b ≤ N, c u b ≠ 0)
    (root : ∀ T, H k M N c 0 T (dot k T x) = 0) :
    ∃ a < count k M N, ∀ i < k, point k M N c a i = x i := by
  obtain ⟨r,hr,v,hv,all,good,coord⟩ := represent k M N c x ne root
  let y := dot k (grid (M+N) v) x
  have nz : poly k M N c r v ≠ 0 := regular hr y good
  have zero : (poly k M N c r v).eval y = 0 := by rw [poly_eval]; exact all _
  obtain ⟨j,hj,ej⟩ := catalog_cover nz (poly_degree _ _ _ _ _ _) zero
  obtain ⟨a,ha,er,ev,eid⟩ := combine hr hv hj
  refine ⟨a,ha,fun i hi => ?_⟩
  simp only [point,er,ev,eid,safe,ite_eq_right nz,ej,numerator_eval,poly_eval]
  exact (coord i hi).symm

section Machine
variable {X : Type} {s : X → Word} {k M N a : X → ℕ} {c : X → Table} {t : X → Term}

theorem count_space (hk : Space s (fun x => ones (k x))) (hm : Short s M) (hn : Short s N) :
    Short s (fun x => count (k x) (M x) (N x)) :=
  (((hm.add hn).succ.radixPow hk).mul hn.succ).mul (width_space hn)

theorem term_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (ha : Short s a)
    (ht : Space s (fun x => (t x).toData.toBits)) :
    ExactInt s (fun x => signed ((t x).eval (point (k x) (M x) (N x) (c x) (a x)))) := by
  have hj : Short s (fun x => rootId (N x) (a x)) := ha.rem (width_space hn)
  have hr : Short s (fun x => orderId (N x) (a x)) := (ha.div (width_space hn)).rem hn.succ
  have hv : Short s (fun x => site (k x) (M x) (N x) (a x)) :=
    ((ha.div (width_space hn)).div hn.succ).rem ((hm.add hn).succ.radixPow hk)
  have hp := safe_space (poly_space hk hm hn hc hr hv) hn (fun _ => poly_degree _ _ _ _ _ _)
  have hd := poly_space hk hm hn hc hr.succ hv
  exact Rational.read_total (N:=fun x => numerator (k x) (M x) (N x) (c x)
      (orderId (N x) (a x)) (site (k x) (M x) (N x) (a x)))
    ht (numerator_space hk hm hn hc hr hv) hd hn (fun _ _ => numerator_degree _ _ _ _ _ _ _)
    (fun _ => poly_degree _ _ _ _ _ _) hp hn
    (fun _ => safe_degree (poly_degree _ _ _ _ _ _)) (fun _ => safe_nonzero _) hj

end Machine
#print axioms point_outside
#print axioms covers
#print axioms count_space
#print axioms term_space

end
end Bridge.Workspace.Polar
