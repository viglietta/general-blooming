import SolverTriangularEquation
import SolverTriangularCoeff

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity Finset Rewrite
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {i a M A B u H g : X → ℕ} {c : X → Polar.Table}

theorem atGrid_space (hi : Space s (fun x => ones (i x)))
    (ha : Space s (fun x => ones (a x))) (hM : Short s M)
    (hc : Walk.Entries s c) (hA : Short s A) (hB : Short s B) (hu : Short s u)
    (hH : Short s H) (hg : Short s g) :
    ExactInt s (fun x => atGrid (i x) (a x) (M x) (c x) (A x) (B x) (u x) (H x) (g x)) := by
  have left := hA.mul (hM.succ.radixPow (ha.unarySucc.unaryAdd hi))
  have middle := hM.succ.radixPow ha.unarySucc
  have low := hM.succ.radixPow ha
  have last := (digits_space hH hg (Short.ofUnary hi)).exactInt
  let part (x : X) (j v : ℕ) :=
    c x (A x*(M x+1)^(a x+1+i x)+(v*(M x+1)^(a x+1)+(j*(M x+1)^a x+u x))) (B x) *
      ∏ l ∈ range (i x), (digits (H x) (g x) l : ℤ) ^ digits (M x) v l
  have row : IntFamily s (fun x j => (∑ v ∈ range ((M x+1)^i x), part x j v) *
      (digits (H x) (g x) (i x) : ℤ)^j) := by
    intro Y t x j hx hj
    have off := (hj.mul (low.lift x hx)).add (hu.lift x hx)
    have sub : IntFamily t (fun y => part (x y) (j y)) := by
      intro Z v y r hy hr
      have ctx := hx.lift y hy
      have addr := (left.lift (x ∘ y) ctx).add
        ((hr.mul (middle.lift (x ∘ y) ctx)).add (off.lift y hy))
      have digit : IntFamily v (fun z l => (digits (H (x (y z))) (g (x (y z))) l : ℤ) ^
          digits (M (x (y z))) (r z) l) := by
        intro V w z l hz hl
        have co := ctx.lift z hz
        have base := digits_space (hH.lift ((x ∘ y) ∘ z) co) (hg.lift ((x ∘ y) ∘ z) co) hl
        exact base.exactInt.pow (digits_space (hM.lift ((x ∘ y) ∘ z) co) (hr.lift z hz) hl)
      exact (hc (x ∘ y) ctx addr (hB.lift (x ∘ y) ctx)).mul
        (digit.prod ((Short.ofUnary hi).lift (x ∘ y) ctx))
    exact (sub.sum ((hM.succ.radixPow hi).lift x hx)).mul ((last.lift x hx).pow hj)
  exact row.sum hM.succ

def first (M w : ℕ) := w%(M+1)
def second (M N w : ℕ) := w/(M+1)%(N+1)
def offset (M N w : ℕ) := w/(M+1)/(N+1)

def menu (i a M N : ℕ) (c : Polar.Table) : Menu i where
  count := (M+1)^a*(N+1)*(M+1)
  deg := i*M+M
  eqn w := atLine i a M c (first M w) (second M N w) (offset M N w)
  grid w := atGrid i a M c (first M w) (second M N w) (offset M N w)
  degree _ := line_degree _ _ _ _ _ _ _
  sample _ := atGrid_eq _ _ _ _ _ _ _

theorem menu_read {N : X → ℕ} (hi : Space s (fun x => ones (i x)))
    (ha : Space s (fun x => ones (a x))) (hM : Short s M) (hN : Short s N)
    (hc : Walk.Entries s c) :
    Menu.Read s (fun x => menu (i x) (a x) (M x) (N x) (c x)) := by
  refine ⟨((hM.succ.radixPow ha).mul hN.succ).mul hM.succ,((Short.ofUnary hi).mul hM).add hM,?_⟩
  intro Y v x w t j ctx hw ht hj
  have left := hM.lift x ctx
  have right := hN.lift x ctx
  have entries : Walk.Entries v (fun y => c (x y)) := by
    intro Z u y l b hy hl hb
    exact hc (x ∘ y) (ctx.lift y hy) hl hb
  exact atGrid_space (c:=fun y => c (x y)) (hi.lift x ctx) (ha.lift x ctx) left entries
    (hw.rem left.succ) ((hw.div left.succ).rem right.succ)
    ((hw.div left.succ).div right.succ) ht hj

#print axioms menu_read
end
end Bridge.Workspace.Triangular.BoxCut
