import SolverTriangularDenseAccess
import SolverVectorRead

namespace Bridge.Workspace.Triangular.Dense
open Complexity Finset Rewrite FiniteDrawing.FiniteZero Thom
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k d b r i : X → ℕ}
    {c : X → ℕ → ℤ} {N : X → ℕ → Poly} {D P : X → Poly}

theorem read (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hc : IntFamily s c) (hn : PolyFamily s N) (hy : PolyAccess s D) (hb : Short s b)
    (bn : ∀ x j, natDegree (N x j) ≤ b x) (bd : ∀ x, natDegree (D x) ≤ b x)
    (hp : PolyAccess s P) (hr : Short s r) (dp : ∀ x, natDegree (P x) ≤ r x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    ExactInt s (fun x => signed (eval (k x) (d x) (c x) (fun j =>
      (N x j).eval (rootAt (r x) (P x).coeff (i x)) /
      (D x).eval (rootAt (r x) (P x).coeff (i x))))) := by
  obtain ⟨Q,hq,dq,eq⟩ := compose (N:=N) hk hd hc hn hy hb bn bd
  have main := hp.read_root hq hr (cost_space hk hd hb) dp dq nz hi
  have den := hp.read_root hy hr hb dp bd nz hi
  have zeros : IntFamily s (fun _ _ => (0:ℤ)) := by
    intro Y u _ _ _ _
    exact ExactInt.const u 0
  have base := signed_integer_space (clear_space (z:=fun _ _ => 0) hk hd hc zeros (ExactInt.const s 1))
  apply (ExactInt.cond (den.eq_bit (ExactInt.const s 0)) base main).change
  intro x
  by_cases h : (D x).eval (rootAt (r x) (P x).coeff (i x)) = 0
  · have e := sign (k x) (d x) (c x) (fun _ => 0) (y:=1) one_ne_zero
    simpa only [decide_eq_true_eq,Rational.signed_zero,h,ite_true,cast,
      Int.cast_one,Int.cast_zero,div_zero,zero_div] using e
  · simp only [decide_eq_true_eq,Rational.signed_zero,ite_eq_right h]
    exact eq x _ h

open Polar (Table rootId orderId site safe_space poly_space poly_degree
  numerator_space numerator_degree safe_degree safe_nonzero point)

theorem point_space {M A t : X → ℕ} {q : X → Table}
    (hk : Space s (fun x => ones (k x))) (hd : Short s d) (hc : IntFamily s c)
    (hm : Short s M) (ha : Short s A) (hq : Walk.Entries s q) (ht : Short s t) :
    ExactInt s (fun x => signed (eval (k x) (d x) (c x) (point (k x) (M x) (A x) (q x) (t x)))) := by
  have hj : Short s (fun x => rootId (A x) (t x)) := ht.rem (width_space ha)
  have hr : Short s (fun x => orderId (A x) (t x)) := (ht.div (width_space ha)).rem ha.succ
  have hv : Short s (fun x => site (k x) (M x) (A x) (t x)) :=
    ((ht.div (width_space ha)).div ha.succ).rem ((hm.add ha).succ.radixPow hk)
  have hp := safe_space (poly_space hk hm ha hq hr hv) ha (fun _ => poly_degree _ _ _ _ _ _)
  have den := poly_space hk hm ha hq hr.succ hv
  exact read (N:=fun x => Polar.numerator (k x) (M x) (A x) (q x)
      (orderId (A x) (t x)) (site (k x) (M x) (A x) (t x)))
    hk hd hc (numerator_space hk hm ha hq hr hv) den ha
    (fun _ _ => numerator_degree _ _ _ _ _ _ _) (fun _ => poly_degree _ _ _ _ _ _)
    hp ha (fun _ => safe_degree (poly_degree _ _ _ _ _ _)) (fun _ => safe_nonzero _) hj

#print axioms point_space
end
end Bridge.Workspace.Triangular.Dense
