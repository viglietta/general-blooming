import SolverContactRadiusJointFrame

namespace Bridge.Workspace.Triangular.Tensor.Combined
open Complexity Rewrite
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n m M N E B R a : X → ℕ}
    {c : ∀ x, Fin (n x) → Polar.Table}
    {f : ∀ x, Input (k x) (n x) (E x) (B x) (R x)}

theorem axis_lift {Y : Type} {u : Y → Word} (hc : Param.AxisAccess s c)
    (x : Y → X) (ctx : Space u (fun y => s (x y))) :
    Param.AxisAccess u (fun y => c (x y)) := by
  intro Z v y i hy hi W t z l b hz hl hb
  exact hc (x ∘ y) i (ctx.lift y hy) hi z hz hl hb

theorem frame_read (hn : Short s n) (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (cap : ∀ x, N x ≤ 2^(m x))
    (hc : Param.AxisAccess s c) (hf : Input.Read s f) (ha : Short s a) :
    Frame.Read s (fun x => frame (M x) (cap x) (c x) (f x) (a x)) := by
  refine ⟨?_,hf.power,?_,hf.right⟩
  · intro Y u x i ctx hi
    have h := digits_space ((hM.add hN).lift x ctx) (ha.lift x ctx) ((hn.lift x ctx).add hi)
    exact h.rem (hN.succ.lift x ctx)
  intro Y u x H t ctx hH ht Z v y j b hy hj hb
  have sub := ctx.lift y hy
  have table : Walk.Entries v (fun z => LocalAxis.pad (c (x (y z))) (j z)) :=
    LocalAxis.pad_space (c:=fun z => c (x (y z))) (hn.lift (x ∘ y) sub)
      (axis_lift (c:=c) hc (x ∘ y) sub) hj
  have hA := digits_space ((hM.add hN).lift (x ∘ y) sub) (ha.lift (x ∘ y) sub) hj
  exact LocalAxis.coeffGrid_space (c:=fun z => LocalAxis.pad (c (x (y z))) (j z))
    (hk.lift (x ∘ y) sub) (hM.lift (x ∘ y) sub) table hA (Short.const v 0)
    (hH.lift y hy) (ht.lift y hy) id (Space.id v) hb

theorem menu_read (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hM : Short s M) (hN : Short s N) (hm : Space s (fun x => ones (m x)))
    (cap : ∀ x, N x ≤ 2^(m x)) (hE : Short s E) (hB : Short s B) (hR : Short s R)
    (hc : Param.AxisAccess s c) (hf : Input.Read s f) :
    Menu.Read s (fun x => menu (M x) (cap x) (c x) (f x)) := by
  have entries : Short s (fun x => count (n x) (M x) (N x)) :=
    (hM.add hN).succ.radixPow (hn.unaryAdd hn)
  have coeff := (((Short.ofUnary hk).mul hM).add hM).add hB
  unfold menu
  apply Frame.batch_read (f:=fun x => frame (M x) (cap x) (c x) (f x))
    hn hm hE coeff hR entries
  intro Y u x j ctx hj
  exact frame_read (c:=fun y => c (x y)) (f:=fun y => f (x y))
    ((Short.ofUnary hn).lift x ctx) (hk.lift x ctx) (hM.lift x ctx) (hN.lift x ctx)
    (fun y => cap (x y)) (axis_lift (c:=c) hc x ctx) (hf.lift x ctx) hj

#print axioms frame_read
#print axioms menu_read
end
end Bridge.Workspace.Triangular.Tensor.Combined
