import SolverBandLimitTable
import SolverBandValid
import SolverPolarFormula
import SolverScaleAxesSpace

namespace Bridge.Workspace.BandLimit
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

open Complexity Param
open scoped Classical

variable {X : Type} {s : X → Word} {q : X → Poly} {g : X → Polar.Table}
    {d M N r i : X → ℕ} {a : X → ℝ}

theorem table_space (hg : Walk.Entries s g) (hr : Short s r) :
    Walk.Entries s (fun x => table (g x) (r x)) := by
  intro Y u x b j ctx hb hj
  have col : IntFamily u (fun y => g (x y) (b y)) := by
    intro Z v y k sub hk
    exact hg (x ∘ y) (ctx.lift y sub) (hb.lift y sub) hk
  exact col.iteratedDerivative (hr.lift x ctx) id (Space.id u) hj

private theorem decEqual {a b : Prop} [ca : Decidable a] (h : a ↔ b) :
    decide a = @decide b (Classical.propDecidable _) := by simp [h]

theorem useful_space (hm : Short s M) (hn : Short s N) (hg : Walk.Entries s g)
    (hq : PolyAccess s q) (hd : Short s d) (dp : ∀ x, natDegree (q x) ≤ d x)
    (nz : ∀ x, q x ≠ 0) (hi : Short s i) (eq : ∀ x, rootAt (d x) (q x).coeff (i x) = a x)
    (hr : Short s r) :
    Space s (fun x => [decide (useful (M x) (N x) (g x) (a x) (r x))]) := by
  unfold useful
  refine (hn.succ.exists_lt
    (fun x b => (derivative^[r x] (row (M x) (g x) b)).eval (a x) ≠ 0) ?_).change ?_
  rotate_left
  · intro x; simp only [List.cons.injEq,and_true,decide_eq_decide]
  intro Y u x b ctx hb
  have p := ScaleAxes.input hm hg x ctx hb
  have read := (hq.lift x ctx).read_root (p.derive (hr.lift x ctx)) (hd.lift x ctx)
    (hm.lift x ctx) (fun y => dp (x y)) (fun _ => (iterated_bound _ _).trans (fromCoeffs_degree _ _))
    (fun y => nz (x y)) (hi.lift x ctx)
  apply (read.eq_bit (ExactInt.const u 0)).notDecide.change
  intro y
  simp only [List.cons.injEq,and_true]
  apply decEqual
  rw [eq]
  exact not_congr (Rational.signed_zero _)

theorem order_space (hm : Short s M) (hn : Short s N) (hg : Walk.Entries s g)
    (hq : PolyAccess s q) (hd : Short s d) (dp : ∀ x, natDegree (q x) ≤ d x)
    (nz : ∀ x, q x ≠ 0) (hi : Short s i) (eq : ∀ x, rootAt (d x) (q x).coeff (i x) = a x) :
    Short s (fun x => order (M x) (N x) (g x) (a x)) := by
  refine hm.sub (IntFamily.last (d:=fun x => mark (M x) (N x) (g x) (a x)) ?_ hm)
  intro Y u x j ctx hj
  have G : Walk.Entries u (fun y => g (x y)) := by
    intro Z v y b t h hb ht
    exact hg (x ∘ y) (ctx.lift y h) hb ht
  have bit := useful_space (g:=fun y => g (x y)) (a:=fun y => a (x y))
    (hm.lift x ctx) (hn.lift x ctx) G (hq.lift x ctx) (hd.lift x ctx)
    (fun y => dp (x y)) (fun y => nz (x y)) (hi.lift x ctx) (fun y => eq (x y))
    ((hm.lift x ctx).sub hj)
  apply (ExactInt.cond bit (ExactInt.const u 1) (ExactInt.const u 0)).change
  intro y
  simp [mark]

#print axioms order_space
#print axioms table_space

end
end Bridge.Workspace.BandLimit
