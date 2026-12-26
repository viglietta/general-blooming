import SolverContactRadiusExpansion

namespace Bridge.Workspace.Triangular.Tensor.Input
open Complexity LeanCanny.ETR Finset Rewrite
open Param.Interp (param spatial sample)
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k n D : X → ℕ} {w : X → Coefs} {f : X → Term}

theorem expansion_read (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hd : Short s D) (hw : Walk.Entries s w) (hf : Space s (fun x => (f x).toData.toBits)) :
    Read s (fun x => expansion (k x) (n x) (D x) (w x) (f x)) := by
  have h := hk.unarySucc.unarySucc
  have read : Param.ReadRHS s (fun x _ => f x) := by
    intro Y u x i ctx _
    exact hf.lift x ctx
  constructor
  · intro Y u x i l j ctx _ hl hj
    exact Param.Interp.spatial_space h hn hd x ctx (Short.const u 0) hl hj
  intro Y r x H u l ctx hH hu hl
  have co := Grid.extract_space (h.unaryAdd hn) hd hw
    (f:=fun x => sample (k x+2) (n x) (D x) (fun _ => f x))
    (Param.Interp.sample_space h hn hd (rhs:=fun x _ => f x) read)
    x ctx (Short.const r 0) hl
  have powers : IntFamily r (fun y j => (digits (H y) (u y) j : ℤ) ^
      param (k (x y)+2) (n (x y)) (D (x y)) 0 (l y) j) := by
    intro Z t y j hy hj
    have e := Param.Interp.param_space h hn hd (x ∘ y) (ctx.lift y hy)
      (Short.const t 0) (hl.lift y hy) hj
    exact (digits_space (hH.lift y hy) (hu.lift y hy) hj).exactInt.pow e
  exact co.mul (powers.prod ((Short.ofUnary hk.unarySucc).lift x ctx))

#print axioms expansion_read
end
end Bridge.Workspace.Triangular.Tensor.Input
