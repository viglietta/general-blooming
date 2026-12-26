import SolverContactRadiusNormalize
import SolverContactRadiusExpand

namespace Bridge.Workspace.Envelope
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Finset
open Emit (ones)
open Triangular.LocalAxis (rows)
noncomputable section

def order (k M d : ℕ) := 2*(k*M + d)
def width (k M N d : ℕ) := Param.extent 2 (k+1) (order k M d) (M+N)
def height (k M d : ℕ) := Polar.order (k+1) (order k M d + 1)

def raw (k M N d : ℕ) (p : Poly) (c : Polar.Table) (A : ℕ) (q : Polar.Table) :=
  (∃ u < (width k M N d + 1)^2, ∃ b ≤ height k M d, q u b ≠ 0) ∧
  ∃ a : ℝ, a ≠ 0 ∧ ∀ z : Fin k → ℝ, (∀ i, p.eval (z i) = 0) →
    ∀ T : ℕ → ℝ, ∃ y : ℝ,
      Polar.H 2 (width k M N d) (height k M d) q 0 T y = 0 ∧
      y^(order k M d + 1) = a * Extremum.twoValue N M (rows M c A z) (T 0) (T 1)

variable {X : Type} {s : X → Word} {k M N d A : X → ℕ} {p : X → Poly} {c : X → Polar.Table}

theorem bounds (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hd : Short s d) :
    Short s (fun x => order (k x) (M x) (d x)) ∧
    Short s (fun x => width (k x) (M x) (N x) (d x)) ∧
    Short s (fun x => height (k x) (M x) (d x)) := by
  have deg := (Short.const s 2).mul (((Short.ofUnary hk).mul hM).add hd)
  have top := (Short.const s 2).mul (deg.succ.radixPow hk.unarySucc)
  exact ⟨deg,(Short.const s (2*2)).mul (top.mul (hM.add hN)),top⟩

theorem eliminate (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (h : RootList s p d) (hc : Walk.Entries s c) (hA : Short s A) :
    ∃ q, Walk.Entries s q ∧ ∀ x, raw (k x) (M x) (N x) (d x) (p x) (c x) (A x) (q x) := by
  let D x := order (k x) (M x) (d x)
  have dim := Short.ofUnary hk
  have hD : Short s D := (bounds hk hM hN h.degree).1
  have le (x : X) : d x ≤ D x + 1 := by unfold D order; omega
  obtain ⟨a,g,ha,nz,hg,axis⟩ := normalize dim hD h le
  let R x := count (k x) (M x) (N x)
  have hR : Short s R := (hM.succ.radixPow hk).mul hN.succ
  have hL := (hD.succ.mul (Short.const s 0).succ).add (hR.mul hM.succ)
  let e x := exps (M x) (N x)
  let q x := data (k x) (M x) (N x) (A x) (c x) (a x)
  have he : Rewrite.FastPowers s (fun x => ScaleMerge.spatial (k x) (D x) 0 (M x) (R x) (e x)) :=
    ScaleMerge.spatial_space (e:=e) dim hD (Short.const _ 0) hM hR
      (by intro Y u x i l j ctx hi hl hj; exact powers_space hM hN x ctx hi hl hj)
  have read : Walk.Entries s (fun x => ScaleMerge.coefficients (D x) 0 (M x) (R x) (g x) (q x)) :=
    ScaleMerge.coefficients_space (g:=g) (q:=q) dim hD (Short.const _ 0) hM hR
      hg (by intro Y u x i j ctx hi hj; exact data_space hk hM hN hA hc ha x ctx hi hj)
  have deg x := degree (n:=k x) (D:=D x) (R:=R x) (e:=e x) (M x) (N x)
    (fun l _ => (weight_bound _ _ _).trans (by unfold D order; omega))
  obtain ⟨Q,b,law⟩ := Param.construct
    (c:=fun x => ScaleMerge.coefficients (D x) 0 (M x) (R x) (g x) (q x))
    (e:=fun x => ScaleMerge.spatial (k x) (D x) 0 (M x) (R x) (e x))
    (p:=fun x => param (k x) (M x) (N x)) (Space.unaryConst s 2) hk.unarySucc hD (hM.add hN) hL
    dim (fun _ => Nat.lt_succ_self _) (ExactInt.const s 1) (fun _ => by decide)
    (by intro Y u x i l j ctx hi hl hj; exact param_space dim hM hN x ctx hi hl hj) he read deg

  refine ⟨Q,b,fun x => ⟨(law x).1,(a x : ℝ)^(k x*M x),
    pow_ne_zero _ (by exact_mod_cast nz x),?_⟩⟩
  intro z roots T
  obtain ⟨y,hy⟩ := Scale.odd_surj (k x*M x+d x)
    ((a x : ℝ)^(k x*M x) * Extremum.twoValue (N x) (M x) (rows (M x) (c x) (A x) z) (T 0) (T 1))
  let Y i := if i = k x then y else (a x : ℝ) * Formula.extend z i
  have low (i : ℕ) (hi : i < k x) : Y i = (a x : ℝ) * Formula.extend z i := ite_eq_right hi.ne
  have last : Y (k x) = y := ite_eq_left rfl
  refine ⟨y,?_,hy⟩
  refine (law x).2 T Y ?_ y (by simp [last])
  apply solve
  · intro i
    rw [low _ i.isLt]
    simpa only [Formula.extend,dite_eq_left i.isLt] using axis x i _ (roots i)
  · rw [last]
    exact hy.trans (expand _ _ _ _ _ z (T 0) (T 1) Y low).symm

#print axioms eliminate
end
end Bridge.Workspace.Envelope
