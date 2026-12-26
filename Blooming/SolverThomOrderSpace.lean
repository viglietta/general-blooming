import SolverThomOrder
import SolverRootSpace

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace
noncomputable section

variable {d : ℕ} {f : ℕ → ℝ} {x y : ℝ} {p : Poly}

theorem polynomial_order (hp : p ≠ 0) (dp : natDegree p ≤ d)
    (hx : p.eval x = 0) (hy : p.eval y = 0) :
    x < y ↔ Before d (fun j => signed ((derivative^[j] p).eval x))
      (fun j => signed ((derivative^[j] p).eval y)) := by
  rw [eval_value dp] at hx hy
  simp only [eval_jet dp]
  exact root_order (coeff_ne hp dp) hx hy

theorem difference_test (d : ℕ) (f : ℕ → ℝ) (x y : ℝ) :
    let a := signs d f x
    let b := signs d f y
    let δ := fun k => a k - b k
    let j := lastNZ δ d
    Before d a b ↔ a (j+1) * δ j < 0 := by
  intro a b δ j
  have hi : j ≤ d := lastNZ_le δ d
  have high (k : ℕ) (hk : j < k) (le : k ≤ d) : a k = b k :=
    sub_eq_zero.mp (lastNZ_high δ d k hk le)
  have top : a d = b d := by simp [a,b,signs,jet,value]
  constructor
  · rintro ⟨k,lt,same,dir⟩
    have eq : j = k := by
      have l : k ≤ j := lastNZ_max δ d k lt.le (sub_ne_zero.mpr (by omega))
      by_contra ne
      have nz : δ j ≠ 0 :=
        lastNZ_exists δ d ⟨k,lt.le,sub_ne_zero.mpr (by omega)⟩
      exact nz (sub_eq_zero.mpr (same j (by omega) hi))
    subst k
    change a (j+1) * (a j - b j) < 0
    rcases dir with ⟨pos,le⟩|⟨neg,ge⟩
    · rwa [pos,one_mul,sub_neg]
    · rwa [neg,neg_one_mul,neg_lt_zero,sub_pos]
  · intro cmp
    change a (j+1) * (a j - b j) < 0 at cmp
    have lt : j < d := lt_of_le_of_ne hi fun eq => by
      rw [eq,top,sub_self,mul_zero] at cmp
      exact lt_irrefl _ cmp
    refine ⟨j,lt,high,?_⟩
    have tri : a (j+1) = -1 ∨ a (j+1) = 0 ∨ a (j+1) = 1 := ternary _
    rcases tri with neg|z|pos
    · right
      exact ⟨neg,by rwa [neg,neg_one_mul,neg_lt_zero,sub_pos] at cmp⟩
    · rw [z,zero_mul] at cmp
      exact (lt_irrefl _ cmp).elim
    · left
      exact ⟨pos,by rwa [pos,one_mul,sub_neg] at cmp⟩

theorem iterated_bound (p : Poly) (j : ℕ) : natDegree (derivative^[j] p) ≤ natDegree p := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (derivative_bound ih).trans (Nat.sub_le _ _)

section
variable {X : Type} {s : X → Word} {P : X → Poly} {d i j : X → ℕ}

theorem PolyAccess.jet_signs (hp : PolyAccess s P) (hd : Short s d)
    (dp : ∀ x, natDegree (P x) ≤ d x) (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    IntFamily s (fun x => signs (d x) (P x).coeff (rootAt (d x) (P x).coeff (i x))) := by
  intro Y u x k ctx hk
  have h := hp.lift x ctx
  have n := hd.lift x ctx
  apply (h.read_root (h.derive hk) n n (fun y => dp (x y))
    (fun y => (iterated_bound _ _).trans (dp (x y))) (fun y => nz (x y)) (hi.lift x ctx)).change
  intro y
  exact congrArg signed (eval_jet (dp (x y)) (k y) _)

theorem PolyAccess.root_lt (hp : PolyAccess s P) (hd : Short s d)
    (dp : ∀ x, natDegree (P x) ≤ d x) (nz : ∀ x, P x ≠ 0) (hi : Short s i) (hj : Short s j) :
    Space s (fun x => [decide
      (rootAt (d x) (P x).coeff (i x) < rootAt (d x) (P x).coeff (j x))]) := by
  let a := fun x => signs (d x) (P x).coeff (rootAt (d x) (P x).coeff (i x))
  let b := fun x => signs (d x) (P x).coeff (rootAt (d x) (P x).coeff (j x))
  let δ := fun x k => a x k - b x k
  have ha : IntFamily s a := hp.jet_signs hd dp nz hi
  have hb : IntFamily s b := hp.jet_signs hd dp nz hj
  have diff : IntFamily s δ := by
    intro Y u x k ctx hk
    exact (ha x ctx hk).sub (hb x ctx hk)
  have last := IntFamily.last (d:=δ) diff hd
  apply ((ha id (Space.id s) last.succ).mul (diff id (Space.id s) last)).sign.change
  intro x
  simp only [List.cons.injEq,and_true,decide_eq_decide,
    label_order (coeff_ne (nz x) (dp x)),difference_test]
  rfl

end
end
#print axioms PolyAccess.root_lt
end FiniteDrawing.FiniteZero.Thom
