import SolverTriangularTensorCoeff
import SolverTriangularAxisTest
import SolverTriangularTensorInput

namespace Bridge.Workspace.Triangular
open Complexity Rewrite Finset
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k M A r H t : X → ℕ} {c : X → Polar.Table}

namespace LocalAxis

theorem coeffGrid_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : Walk.Entries s c) (hA : Short s A) (hr : Short s r) (hH : Short s H)
    (ht : Short s t) :
    IntFamily s (fun x => coeffGrid (k x) (M x) (c x) (A x) (r x) (H x) (t x)) := by
  have level := (digits_space hH ht (Short.ofUnary hk)).exactInt
  have data : IntFamily s (fun x => simpleGrid (k x) (M x) (c x) (A x) (H x) (t x)) := by
    intro Y v x b ctx hb
    let p y u := entry (k (x y)) (M (x y)) (c (x y)) (A (x y)) (b y) u (H (x y)) (t (x y)) *
      (digits (H (x y)) (t (x y)) (k (x y)) : ℤ)^u
    have rows : IntFamily v p := by
      intro Z w y u hy hu
      have co := ctx.lift y hy
      have coeff := entry_space (c:=fun z => c ((x ∘ y) z)) (hk.lift (x ∘ y) co)
        (hM.lift (x ∘ y) co) (entries_lift hc (x ∘ y) co) (hA.lift (x ∘ y) co)
        (hb.lift y hy) hu (hH.lift (x ∘ y) co) (ht.lift (x ∘ y) co)
      exact coeff.mul ((level.lift (x ∘ y) co).pow hu)
    exact rows.sum (hM.succ.lift x ctx)
  intro Y v x j hx hj
  exact data.iteratedDerivative hr x hx hj

#print axioms coeffGrid_space
end LocalAxis

namespace Tensor.Input
variable {n E B R : X → ℕ} {f : ∀ x, Input (k x) (n x) (E x) (B x) (R x)}

theorem Read.lift (h : Read s f) {Y : Type} {v : Y → Word}
    (x : Y → X) (ctx : Space v (fun y => s (x y))) : Read v (fun y => f (x y)) := by
  refine ⟨FastPowers.lift (e:=fun x _ => (f x).e) h.power x ctx,?_⟩
  intro Z w y H' t' l hy hh ht hl
  exact h.right (x ∘ y) (ctx.lift y hy) hh ht hl

end Tensor.Input
end Bridge.Workspace.Triangular
