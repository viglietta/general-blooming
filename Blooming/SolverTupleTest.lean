import SolverTupleTestLift
import SolverSignTupleChoose
import SolverJetFamily

namespace Bridge.Workspace.TupleTest
open Complexity FiniteDrawing.FiniteZero Thom Thom.Rational
open Param (Bivariate)
noncomputable section

variable {X : Type} {s : X → Word} {M N m r i : X → ℕ} {g : X → Polar.Table}
    {A B D P : X → Poly}

theorem compose₂ (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (ha : PolyAccess s A) (hb : PolyAccess s B) (hd : PolyAccess s D) (hm : Short s m)
    (da : ∀ x, natDegree (A x) ≤ m x) (db : ∀ x, natDegree (B x) ≤ m x)
    (dd : ∀ x, natDegree (D x) ≤ m x) :
    ∃ H : X → Poly, PolyAccess s H ∧ (∀ x, natDegree (H x) ≤ 2*M x*m x + 2*N x*m x) ∧
      ∀ x t, (D x).eval t ≠ 0 → signed ((H x).eval t) = signed
        (Bivariate (M x) (N x) (g x) ((A x).eval t / (D x).eval t) ((B x).eval t / (D x).eval t)) := by
  let F x t := lift₂ (M x) (N x) (fun j i => (g x j i : ℝ))
    ((A x).eval t) ((B x).eval t) ((D x).eval t)
  have bound (x) : Bounded (2*M x*m x + 2*N x*m x) (F x) :=
    lift₂_bounded (M x) (N x) (fun j i => (g x j i : ℝ))
      (a:=fun t => (A x).eval t) (b:=fun t => (B x).eval t) (d:=fun t => (D x).eval t)
      ⟨A x,da x,fun _ => rfl⟩ ⟨B x,db x,fun _ => rfl⟩ ⟨D x,dd x,fun _ => rfl⟩
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨b,hb,eb⟩ := hb
  obtain ⟨d,hd,ed⟩ := hd
  let v x t := lift₂ (M x) (N x) (g x)
    (atNat (a x) (m x) t) (atNat (b x) (m x) t) (atNat (d x) (m x) t)
  have grid : IntFamily s v := by
    intro Y u x t ctx ht
    have row : Walk.Entries u (fun y => g (x y)) := by
      intro Z w y i j e hi hj
      exact hg (x ∘ y) (ctx.lift y e) hi hj
    exact lift₂_space (g:=fun y => g (x y)) (hM.lift x ctx) (hN.lift x ctx) row
      (atNat_space (c:=fun y => a (x y)) (ha.lift x ctx) (hm.lift x ctx) ht)
      (atNat_space (c:=fun y => b (x y)) (hb.lift x ctx) (hm.lift x ctx) ht)
      (atNat_space (c:=fun y => d (x y)) (hd.lift x ctx) (hm.lift x ctx) ht)
  have vals (x t) : (v x t : ℝ) = F x t := by
    unfold v F
    rw [lift₂_cast,atNat_real (da x) (ea x),atNat_real (db x) (eb x),atNat_real (dd x) (ed x)]
  obtain ⟨H,hH,deg,eq⟩ := interpolate_access (v:=v) (cap_space hM hN hm) bound grid vals
  exact ⟨H,hH,deg,fun x t ne => (eq x t).trans (lift₂_sign _ _ _ _ _ ne)⟩

theorem read_bivariate (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (ha : PolyAccess s A) (hb : PolyAccess s B) (hd : PolyAccess s D) (hm : Short s m)
    (da : ∀ x, natDegree (A x) ≤ m x) (db : ∀ x, natDegree (B x) ≤ m x)
    (dd : ∀ x, natDegree (D x) ≤ m x)
    (hp : PolyAccess s P) (hr : Short s r) (dp : ∀ x, natDegree (P x) ≤ r x)
    (nz : ∀ x, P x ≠ 0) (hi : Short s i) :
    ExactInt s (fun x => signed (Bivariate (M x) (N x) (g x)
      ((A x).eval (rootAt (r x) (P x).coeff (i x)) / (D x).eval (rootAt (r x) (P x).coeff (i x)))
      ((B x).eval (rootAt (r x) (P x).coeff (i x)) / (D x).eval (rootAt (r x) (P x).coeff (i x))))) := by
  obtain ⟨H,hH,deg,eq⟩ := compose₂ hM hN hg ha hb hd hm da db dd
  have main := hp.read_root hH hr (cap_space hM hN hm) dp deg nz hi
  have den := hp.read_root hd hr hm dp dd nz hi
  have zero := signed_integer_space (hg id (Space.id s) (Short.const s 0) (Short.const s 0))
  apply (ExactInt.cond (den.eq_bit (ExactInt.const s 0)) zero main).change
  intro x
  simp only [decide_eq_true_eq,signed_zero]
  split
  · rename_i e
    rw [e,div_zero,div_zero,origin]
    rfl
  · exact eq _ _ (by assumption)

#print axioms read_bivariate
end
end Bridge.Workspace.TupleTest

namespace Bridge.Workspace.Polar
open Complexity FiniteDrawing.FiniteZero.Thom
open Param (Bivariate)
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k m n M N a i j : X → ℕ} {c g : X → Table}

theorem point_bivariate (hk : Space s (fun x => ones (k x))) (hm : Short s m)
    (hn : Short s n) (hc : Walk.Entries s c) (ha : Short s a)
    (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (hi : Short s i) (hj : Short s j) :
    ExactInt s (fun x => signed (Bivariate (M x) (N x) (g x)
      (point (k x) (m x) (n x) (c x) (a x) (i x))
      (point (k x) (m x) (n x) (c x) (a x) (j x)))) := by
  have hl : Short s (fun x => rootId (n x) (a x)) := ha.rem (width_space hn)
  have hr : Short s (fun x => orderId (n x) (a x)) := (ha.div (width_space hn)).rem hn.succ
  have hv : Short s (fun x => site (k x) (m x) (n x) (a x)) :=
    ((ha.div (width_space hn)).div hn.succ).rem ((hm.add hn).succ.radixPow hk)
  have hp := safe_space (poly_space hk hm hn hc hr hv) hn (fun _ => poly_degree _ _ _ _ _ _)
  have hd := poly_space hk hm hn hc hr.succ hv
  have A := numerator_space hk hm hn hc hr hv id (Space.id s) hi
  have B := numerator_space hk hm hn hc hr hv id (Space.id s) hj
  exact TupleTest.read_bivariate hM hN hg A B hd hn
    (fun _ => numerator_degree _ _ _ _ _ _ _) (fun _ => numerator_degree _ _ _ _ _ _ _)
    (fun _ => poly_degree _ _ _ _ _ _) hp hn
    (fun _ => safe_degree (poly_degree _ _ _ _ _ _)) (fun _ => safe_nonzero _) hl

theorem tuple_bivariate {P : ∀ x, Fin (k x) → Poly} {D : X → ℕ}
    {d b : ∀ x, Fin (k x) → ℕ} {z : X → ℕ → ℝ}
    (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hp : Companion.Family s P) (hd : AxisValues s d)
    (dp : ∀ x i, natDegree (P x i) ≤ d x i) (nz : ∀ x i, P x i ≠ 0)
    (bound : ∀ x i, natDegree (P x i) ≤ D x) (hb : AxisValues s b)
    (ok : ∀ x i, HasLabel (d x i) (P x i) (b x i) (z x i.val))
    (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (hi : Short s i) (hj : Short s j) (li : ∀ x, i x < k x) (lj : ∀ x, j x < k x) :
    ExactInt s (fun x => signed (Bivariate (M x) (N x) (g x) (z x (i x)) (z x (j x)))) := by
  obtain ⟨m,n,c,a,hm,hn,hc,ha,e⟩ :=
    realize_tuple (P:=P) (z:=z) hk hD hp hd dp nz bound hb ok
  apply (point_bivariate (c:=c) hk hm hn hc ha hM hN hg hi hj).change
  intro x
  rw [e x _ (li x),e x _ (lj x)]

theorem point_jets (hk : Space s (fun x => ones (k x))) (hm : Short s m)
    (hn : Short s n) (hc : Walk.Entries s c) (ha : Short s a)
    (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (hi : Short s i) (hj : Short s j) :
    IntFamily s (fun x => signs (N x) (JetFamily.atLevel (M x) (g x)
      (point (k x) (m x) (n x) (c x) (a x) (i x)))
      (point (k x) (m x) (n x) (c x) (a x) (j x))) := by
  intro Y u x r ctx hr
  have table : Walk.Entries u (fun y => c (x y)) := by
    intro Z w y l t e hl ht
    exact hc (x ∘ y) (ctx.lift y e) hl ht
  have law : Walk.Entries u (fun y => g (x y)) := by
    intro Z w y l t e hl ht
    exact hg (x ∘ y) (ctx.lift y e) hl ht
  apply (point_bivariate (k:=k ∘ x) (c:=c ∘ x)
    (g:=fun y => JetFamily.table (g (x y)) (r y)) (hk.lift x ctx)
    (hm.lift x ctx) (hn.lift x ctx) table (ha.lift x ctx) (hM.lift x ctx)
    ((hN.lift x ctx).sub hr) (JetFamily.table_space (c:=g ∘ x) law hr)
    (hi.lift x ctx) (hj.lift x ctx)).change
  intro y
  exact congrArg signed (JetFamily.eval _ _ _ _ _ _)

#print axioms point_jets
#print axioms point_bivariate
#print axioms tuple_bivariate
end
end Bridge.Workspace.Polar
