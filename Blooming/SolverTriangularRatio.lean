import SolverTriangularRelation
import SolverPolyInputs

namespace Bridge.Workspace.Triangular.Fixed
open Complexity Rewrite Finset FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)
noncomputable section

def probe (N a b A B j i : ℕ) :=
  let r := j % (N+1)
  unit a (A*r) i + unit b (B*(N-r)) i

theorem probe_bound (k N a b A B j : ℕ) (ha : a < k) (hb : b < k) :
    weight k (probe N a b A B j) ≤ (A+B)*N := by
  simp only [weight,probe,sum_add_distrib]
  simp [unit,ha,hb,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem probe_eval {k N a b A B j : ℕ} (ha : a < k) (hb : b < k) (hj : j < N+1)
    {z : ℕ → ℝ} {x : ℝ} (eq : z a ^ A = x * z b ^ B) :
    mon k z (probe N a b A B j) = x^j * (z b ^ B)^N := by
  have single (r i : ℕ) (hi : i < k) : (∏ l ∈ range k, z l ^ unit i r l) = z i ^ r := by
    rw [prod_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [unit]
    · exact fun l _ h => by simp [unit,h]
  simp only [mon,probe,Nat.mod_eq_of_lt hj,pow_add,prod_mul_distrib,single _ _ ha,single _ _ hb]
  rw [pow_mul,pow_mul,eq,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]

variable {X : Type} {s : X → Word} {k D L N a b A B : X → ℕ}
    {e : X → Powers} {c : X → Coefs}

theorem probe_access (hn : Short s N) (ha : Short s a) (hb : Short s b)
    (hA : Short s A) (hB : Short s B) :
    Seeds s (fun x => probe (N x) (a x) (b x) (A x) (B x)) := by
  intro Y v x j i hx hj hi
  have r := hj.rem (hn.succ.lift x hx)
  exact (unit_space (ha.lift x hx) ((hA.lift x hx).mul r) hi).add
    (unit_space (hb.lift x hx) ((hB.lift x hx).mul ((hn.lift x hx).sub r)) hi)

theorem ratio (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hL : Short s L) (he : FastPowers s e) (hc : Walk.Entries s c)
    (ha : Short s a) (hb : Short s b) (hA : Short s A) (hB : Short s B)
    (la : ∀ x, a x < k x) (lb : ∀ x, b x < k x)
    (deg : ∀ x, ∀ i < k x, ∀ t < L x, weight (k x) (e x i t) ≤ D x) :
    ∃ p : X → Poly, PolyAccess s p ∧ ∀ x, p x ≠ 0 ∧ natDegree (p x) ≤ (D x + 1)^k x ∧
      ∀ z : ℕ → ℝ, System (k x) (D x) (L x) (e x) (c x) (1,z) →
        z (b x) ^ B x ≠ 0 → ∀ r : ℝ, z (a x) ^ A x = r * z (b x) ^ B x → (p x).eval r = 0 := by
  let n (x : X) := (D x + 1)^k x
  have count : Short s n := hD.succ.radixPow hk
  have aux := hD.add ((hA.add hB).mul count)
  obtain ⟨f,hf,spec⟩ := relation hk hD aux hL he hc (probe_access count ha hb hA hB)
    (fun _ => Nat.le_add_right _ _)
    (fun x j => (probe_bound _ _ _ _ _ _ j (la x) (lb x)).trans (Nat.le_add_left _ _)) deg
  refine ⟨_,PolyAccess.ofCoeffs count hf,fun x =>
    ⟨fromCoeffs_ne (spec x).1,fromCoeffs_degree _ _,?_⟩⟩
  intro z hz nz r eq
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero (n x) nz)
  rw [fromCoeffs_value,FiniteDrawing.FiniteZero.Thom.value,sum_mul]
  refine Eq.trans ?_ ((spec x).2 z hz)
  exact sum_congr rfl fun j hj => by
    rw [probe_eval (la x) (lb x) (mem_range.mp hj) eq,mul_assoc]

#print axioms ratio
end
end Bridge.Workspace.Triangular.Fixed
