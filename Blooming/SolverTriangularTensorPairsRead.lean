import SolverTriangularTensorPairs
import SolverTriangularTensorCoeffRead

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity Rewrite
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k M m N A D r l : X → ℕ} {c : X → Polar.Table}

theorem pair_read (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : Walk.Entries s c) (hA : Short s A) (hD : Short s D)
    (hr : Short s r) (hl : Short s l) (cap : ∀ x, N x ≤ 2^m x) (le : ∀ x, D x ≤ N x) :
    Tensor.Frame.Read s (fun x => pair (k x) (M x) (cap x) (c x) (A x) (le x) (r x) (l x)) := by
  constructor
  · intro Y v x i ctx _
    exact (hD.sub hl).lift x ctx
  · intro Y v x i b j ctx _ hb _
    exact hb
  · intro Y v x H t ctx hH ht Z w y b j hy _ hj
    have co := ctx.lift y hy
    exact coeffGrid_space (c:=fun z => c ((x ∘ y) z))
      (hk.lift (x ∘ y) co) (hM.lift (x ∘ y) co) (entries_lift hc (x ∘ y) co)
      (hA.lift (x ∘ y) co) (hl.lift (x ∘ y) co) (hH.lift y hy) (ht.lift y hy)
      id (Space.id w) hj
  · intro Y v x H t j ctx hH ht hj
    exact coeffGrid_space (c:=fun y => c (x y))
      (hk.lift x ctx) (hM.lift x ctx) (entries_lift hc x ctx)
      (hA.lift x ctx) (hr.lift x ctx) hH ht id (Space.id v) hj

theorem pair_size (hM : Short s M) (hN : Short s N) :
    Short s (fun x => (M x+N x+1)^4) :=
  (hM.add hN).succ.radixPow (Space.unaryConst s 4)

theorem pair_degree (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hm : Space s (fun x => ones (m x))) :
    Short s (fun x => Tensor.Frame.budget 1 (m x) (N x) (k x*M x+M x)) := by
  have hB := ((Short.ofUnary hk).mul hM).add hM
  have one := Space.unaryConst s 1
  exact hB.add ((Short.two_pow (hm.unaryMul one)).mul
    (hB.add ((Short.const s 1).mul (hN.mul hB))))

theorem frame_count (hm : Space s (fun x => ones (m x))) :
    Short s (fun x => Tensor.Frame.count 1 (m x)) :=
  (Short.const s 1).add (Short.two_pow (hm.unaryMul (Space.unaryConst s 1))).succ

theorem pairMenu_read (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (hc : Walk.Entries s c) (hm : Space s (fun x => ones (m x)))
    (cap : ∀ x, N x ≤ 2^m x) :
    Menu.Read s (fun x => pairMenu (k x) (M x) (cap x) (c x)) := by
  apply Menu.batch_read (M:=fun x j => (guessPair (k x) (M x) (cap x) (c x) j).menu)
    (pair_size hM hN) (frame_count hm) (pair_degree hk hM hN hm) _ (fun _ _ => le_rfl)
  intro Y v x u ctx hu
  have digit (i : ℕ) := digits_space ((hM.add hN).lift x ctx) hu (Short.const v i)
  have height := hN.lift x ctx
  have deg := (digit 1).rem height.succ
  have hi := hk.lift x ctx
  have lo := hM.lift x ctx
  have read := pair_read (c:=fun y => c (x y)) hi lo (entries_lift hc x ctx) (digit 0) deg
    (digit 2) (digit 3) (fun y => cap (x y)) (fun y => guess_le (M (x y)) (N (x y)) (u y))
  exact read.menu (Space.unaryConst v 1) (hm.lift x ctx) height (deg.sub (digit 2)).succ
    (((Short.ofUnary hi).mul lo).add lo)

#print axioms pairMenu_read
end
end Bridge.Workspace.Triangular.LocalAxis
