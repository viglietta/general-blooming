import SolverSignTupleLift

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace
noncomputable section

def UnaryTests {X : Type} (s : X → Word) (a : X → ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃u : Y → Word⦄ (x : Y → X) {Q : Y → Poly} {d : Y → ℕ},
    Space u (fun y => s (x y)) → PolyAccess u Q → Short u d →
    (∀ y, natDegree (Q y) ≤ d y) →
      ExactInt u (fun y => signed ((Q y).eval (a (x y))))

variable {X : Type} {s : X → Word} {a : X → ℝ}
    {P : X → Poly} {d i : X → ℕ}

theorem PolyAccess.unary_root (hp : PolyAccess s P) (hd : Short s d)
    (dp : ∀ x, natDegree (P x) ≤ d x) (nz : ∀ x, P x ≠ 0)
    (hi : Short s i) :
    UnaryTests s (fun x => rootAt (d x) (P x).coeff (i x)) := by
  intro Y u x Q k ctx hq hk dq
  exact (hp.lift x ctx).read_root hq (hd.lift x ctx) hk
    (fun y => dp (x y)) dq (fun y => nz (x y)) (hi.lift x ctx)

theorem UnaryTests.ratio {A B : X → Poly} {m : X → ℕ}
    (ha : PolyAccess s A) (hb : PolyAccess s B) (hm : Short s m)
    (da : ∀ x, natDegree (A x) ≤ m x) (db : ∀ x, natDegree (B x) ≤ m x)
    (hp : PolyAccess s P) (hd : Short s d) (dp : ∀ x, natDegree (P x) ≤ d x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    UnaryTests s (fun x => (A x).eval (rootAt (d x) (P x).coeff (i x)) /
      (B x).eval (rootAt (d x) (P x).coeff (i x))) := by
  intro Y u x Q k ctx hq hk dq
  exact Rational.read_unary hq hk dq (ha.lift x ctx) (hb.lift x ctx)
    (hm.lift x ctx) (fun y => da (x y)) (fun y => db (x y))
    (hp.lift x ctx) (hd.lift x ctx) (fun y => dp (x y)) (fun y => nz (x y)) (hi.lift x ctx)

theorem UnaryTests.sign (h : UnaryTests s a) : ExactInt s (fun x => signed (a x)) := by
  let p : Poly := Polynomial.monomial 1 1
  have hp : PolyAccess s (fun _ => p) := by
    refine ⟨fun _ j => if j = 1 then 1 else 0,?_,?_⟩
    · intro Y u x i ctx hi
      apply (ExactInt.cond (hi.eq_bit (Short.const u 1))
        (ExactInt.const u 1) (ExactInt.const u 0)).change
      intro y
      simp
    · intro x j
      simp [p,Polynomial.coeff_monomial,Finsupp.single_apply]
  apply (h id (Space.id s) hp (Short.const s 1)
    (fun _ => (mono_exact 1 (one_ne_zero : (1:ℝ) ≠ 0)).eq.le)).change
  intro x
  simp [p]

theorem UnaryTests.jet_signs (h : UnaryTests s a) (hp : PolyAccess s P)
    (hd : Short s d) (dp : ∀ x, natDegree (P x) ≤ d x) :
    IntFamily s (fun x => signs (d x) (P x).coeff (a x)) := by
  intro Y u x k ctx hk
  apply (h x ctx ((hp.lift x ctx).derive hk) (hd.lift x ctx)
    (fun y => (iterated_bound _ _).trans (dp (x y)))).change
  intro y
  exact congrArg signed (eval_jet (dp (x y)) (k y) _)

private theorem same_root {d : ℕ} {f : ℕ → ℝ} (nz : ∃ j ≤ d, f j ≠ 0)
    {a b : ℝ} (zero : value d f b = 0) :
    let δ := fun j => signs d f a j - signs d f b j
    δ (lastNZ δ d) = 0 ↔ a = b := by
  intro δ
  constructor
  · intro test
    have same (j) (hj : j ≤ d) : sign (jet d f j a) = sign (jet d f j b) := by
      apply (signed_eq_iff _ _).mp
      apply sub_eq_zero.mp
      exact not_ne_iff.mp fun ne => lastNZ_exists δ d ⟨j,hj,ne⟩ test
    have za : value d f a = 0 := by
      have eq := (signed_eq_iff _ _).mpr (same 0 (Nat.zero_le _))
      simpa only [jet_zero,zero,(Rational.signed_zero _).mpr (rfl : (0:ℝ) = 0),
        Rational.signed_zero] using eq
    exact signature_injective nz za zero (funext fun j => same _ j.isLt)
  · intro eq
    simp [δ,eq]

theorem UnaryTests.eq_root (h : UnaryTests s a) (hp : PolyAccess s P) (hd : Short s d)
    (dp : ∀ x, natDegree (P x) ≤ d x) (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    Space s (fun x => [decide (a x = rootAt (d x) (P x).coeff (i x))]) := by
  let b := fun x => rootAt (d x) (P x).coeff (i x)
  let δ := fun x j => signs (d x) (P x).coeff (a x) j - signs (d x) (P x).coeff (b x) j
  have diff : IntFamily s δ := by
    intro Y u x j ctx hj
    exact (h.jet_signs hp hd dp x ctx hj).sub (hp.jet_signs hd dp nz hi x ctx hj)
  have test := (diff id (Space.id s) (IntFamily.last (d:=δ) diff hd)).eq_bit (ExactInt.const s 0)
  have zero := h.sign.eq_bit (ExactInt.const s 0)
  have good := (hp.read_root hp hd hd dp dp nz hi).eq_bit (ExactInt.const s 0)
  apply (Space.cond good test zero).change
  intro x
  simp only [id_eq,decide_eq_true_eq,Rational.signed_zero,eval_value (dp x)]
  by_cases z : value (d x) (P x).coeff (b x) = 0
  · rw [ite_eq_left z]
    exact congrArg (fun t : Bool => [t])
      (decide_eq_decide.mpr (same_root (coeff_ne (nz x) (dp x)) z (a:=a x)))
  · have no : ¬occupied (d x) (P x).coeff (modulus (d x) (P x).coeff) (i x) :=
      fun occ => z (rootAt_spec occ).1
    rw [ite_eq_right z,rootAt,dite_eq_right no]

#print axioms UnaryTests.ratio
#print axioms UnaryTests.eq_root
end
end FiniteDrawing.FiniteZero.Thom
