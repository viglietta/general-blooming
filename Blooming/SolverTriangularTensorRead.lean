import SolverTriangularTensorGap
import SolverTriangularTensorSpace

namespace Bridge.Workspace.Triangular.Tensor.Frame
open Complexity Rewrite
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n m E B R : X → ℕ}
    {f : ∀ x, Frame (k x) (n x) (m x) (E x) (B x) (R x)}

structure Read (s : X → Word)
    (f : ∀ x, Frame (k x) (n x) (m x) (E x) (B x) (R x)) : Prop where
  degree : NatRow s (fun x => (f x).d)
  power : FastPowers s (fun x _ => (f x).e)
  left : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {H t : Y → ℕ},
    Space u (fun y => s (x y)) → Short u H → Short u t →
    Walk.Entries u (fun y => (f (x y)).S (H y) (t y))
  right : Polar.WeightAccess s (fun x => (f x).T)

theorem Read.grid (h : Read s f) (hn : Space s (fun x => ones (n x)))
    (hm : Space s (fun x => ones (m x))) (hE : Short s E) (hR : Short s R) :
    Polar.WeightAccess s (fun x => (f x).grid) := by
  intro Y u x j H t hx hj hH ht
  have coeff : IntFamily u (fun y => (f (x y)).T (H y) (t y)) := by
    intro Z v y a ctx ha
    exact h.right (x ∘ y) (hx.lift y ctx) (hH.lift y ctx) (ht.lift y ctx) ha
  have d : NatRow u (fun y => (f (x y)).d) := by
    intro Z v y i ctx hi
    exact h.degree (x ∘ y) (hx.lift y ctx) hi
  let A y := intMatrix (n (x y)) (m (x y)) (E (x y)) (R (x y)) (f (x y)).d
    (f (x y)).e ((f (x y)).S (H y) (t y)) ((f (x y)).T (H y) (t y))
  have entries : Walk.Entries u A :=
    matrix_space (d:=fun y => (f (x y)).d) (e:=fun y => (f (x y)).e)
      (p:=fun y => (f (x y)).S (H y) (t y)) (q:=fun y => (f (x y)).T (H y) (t y))
      ((Short.ofUnary hn).lift x hx) (hm.lift x hx) (hE.lift x hx) (hR.lift x hx)
      d (FastPowers.lift (e:=fun x _ => (f x).e) h.power x hx) (h.left x hx hH ht) coeff
  exact entries.char ((hm.unaryMul hn).lift x hx) id (Space.id u) hj

theorem Read.menu (h : Read s f) (hn : Space s (fun x => ones (n x)))
    (hm : Space s (fun x => ones (m x))) (hE : Short s E) (hR : Short s R)
    (hB : Short s B) : Menu.Read s (fun x => (f x).menu) := by
  have dim := Short.ofUnary hn
  have cap := Short.two_pow (hm.unaryMul hn)
  have lead : Menu.Read s (fun x => (f x).leadMenu) := by
    refine ⟨dim,hB,?_⟩
    intro Y v x j H t ctx hj hH ht
    have data := h.left x ctx hH ht id (Space.id v) hj (h.degree x ctx hj)
    apply (ExactInt.cond (hj.lt_bit (dim.lift x ctx)) data (ExactInt.const v 0)).change
    intro y
    simp [leadMenu,Menu.fromRows]
  have coeffs : Menu.Read s (fun x => (f x).coeffMenu) := by
    refine ⟨cap.succ,cap.mul (hB.add (dim.mul (hE.mul hB))),?_⟩
    intro Y v x j H t ctx hj hH ht
    have data := h.grid hn hm hE hR x ctx hj hH ht
    apply (ExactInt.cond (hj.lt_bit (cap.succ.lift x ctx)) data (ExactInt.const v 0)).change
    intro y
    simp [coeffMenu,Menu.fromRows]
  exact lead.union coeffs

#print axioms Read.menu
end
end Bridge.Workspace.Triangular.Tensor.Frame
