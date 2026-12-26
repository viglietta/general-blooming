import SolverPolyAccess
import SolverWalkCoeff

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace Finset
open Bridge.Workspace.Walk (Entries coeffs)
noncomputable section

def PolyFamily {X : Type} (s : X → Word) (F : X → ℕ → Poly) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → PolyAccess u (fun y => F (x y) (i y))

variable {X : Type} {s : X → Word} {n : X → ℕ} {F : X → ℕ → Poly}

theorem PolyFamily.entries (h : PolyFamily s F) :
    ∃ a : X → ℕ → ℕ → ℤ, Entries s a ∧ ∀ x i j, (a x i j : ℝ) = (F x i).coeff j := by
  have each (i : ℕ) : PolyAccess s (fun x => F x i) :=
    h id (Space.id s) (Short.const s i)
  unfold PolyAccess at each
  choose f hf using each
  refine ⟨fun x i => f i x,?_,fun x i j => (hf i).2 x j⟩
  intro Y u x i j hx hi hj
  obtain ⟨g,hg,eg⟩ := h x hx hi
  apply (IntFamily.get hg hj).change
  intro y
  exact Int.cast_injective ((eg y (j y)).trans ((hf (i y)).2 (x y) (j y)).symm)

theorem coeffs_real (a : ℕ → ℕ → ℤ) (F : ℕ → Poly)
    (ha : ∀ i j, (a i j : ℝ) = (F i).coeff j) (n j : ℕ) :
    (coeffs a n j : ℝ) = (∏ i ∈ range n, F i).coeff j := by
  induction n generalizing j with
  | zero => simp [coeffs,Polynomial.coeff_one]
  | succ n ih =>
    rw [coeffs,prod_range_succ,Int.cast_sum,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ _ (antidiagonal j)
        (fun {_} => mem_antidiagonal),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul,ih,ha]

theorem PolyFamily.prod (h : PolyFamily s F) (hn : Short s n) :
    PolyAccess s (fun x => ∏ i ∈ range (n x), F x i) := by
  obtain ⟨a,ha,ea⟩ := PolyFamily.entries h
  refine ⟨fun x => coeffs (a x) (n x),?_,fun x => coeffs_real (a x) (F x) (ea x) (n x)⟩
  intro Y u x j hx hj
  have e : Entries u (fun y => a (x y)) := by
    intro Z v y i k hy hi hk
    exact ha (x ∘ y) (hx.lift y hy) hi hk
  exact e.coefficient (hn.lift x hx) hj

variable {P Q : X → Poly}

theorem PolyAccess.cond {p : X → Bool} (test : Space s (fun x => [p x]))
    (hp : PolyAccess s P) (hq : PolyAccess s Q) :
    PolyAccess s (fun x => if p x then P x else Q x) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  refine ⟨fun x i => if p x then a x i else b x i,?_,?_⟩
  · intro Y u x i hx hi
    exact ExactInt.cond (test.lift x hx) (ha x hx hi) (hb x hx hi)
  · intro x i
    cases xp : p x <;> simp [xp,ea,eb]

theorem PolyAccess.one (s : X → Word) : PolyAccess s (fun _ => (1 : Poly)) := by
  refine ⟨fun _ j => if j = 0 then 1 else 0,?_,?_⟩
  · intro Y u x i _ hi
    apply (ExactInt.cond hi.zero_bit (ExactInt.const u 1) (ExactInt.const u 0)).change
    intro y
    simp
  · intro x i
    simp [Polynomial.coeff_one]

theorem PolyAccess.mul (hp : PolyAccess s P) (hq : PolyAccess s Q) :
    PolyAccess s (fun x => P x * Q x) := by
  let G := fun x i => if i = 0 then P x else Q x
  have family : PolyFamily s G := by
    intro Y u x i hx hi
    simpa [G] using PolyAccess.cond hi.zero_bit (hp.lift x hx) (hq.lift x hx)
  have h := PolyFamily.prod family (Short.const s 2)
  simpa [G,prod_range_succ] using h

theorem degree_mul_le (p q : Poly) : natDegree (p*q) ≤ natDegree p + natDegree q :=
  degree_le_iff.mpr (fun _ h => product_above h)

theorem prod_degree (F : ℕ → Poly) (n D : ℕ) (h : ∀ i < n, natDegree (F i) ≤ D) :
    natDegree (∏ i ∈ range n, F i) ≤ n * D := by
  induction n with
  | zero =>
    apply degree_le_iff.mpr
    intro i hi
    simp [Polynomial.coeff_one,show i ≠ 0 by omega]
  | succ n ih =>
    rw [prod_range_succ,Nat.succ_mul]
    exact (degree_mul_le _ _).trans
      (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

end
#print axioms PolyFamily.prod
#print axioms PolyAccess.mul
#print axioms PolyAccess.one
#print axioms PolyAccess.cond
#print axioms prod_degree
end FiniteDrawing.FiniteZero.Thom
