import SolverTriangularTensorRead
import SolverTriangularBatch

namespace Bridge.Workspace.Triangular.Tensor.Frame
open Complexity
open Bridge.Emit (ones)
noncomputable section

def count (n m : ℕ) := n+(2^(m*n)+1)
theorem count_pos (n m : ℕ) : 0 < count n m :=
  (Nat.succ_pos (2^(m*n))).trans_le (Nat.le_add_left _ n)

def budget (n m E B : ℕ) := B+2^(m*n)*cost n B E

variable {k n m E B R : ℕ}

def batch (f : ℕ → Frame k n m E B R) (r : ℕ) : Menu k :=
  Menu.batch (fun j => (f j).menu) r (count n m) (budget n m E B) (fun _ => le_rfl)

theorem batch_root {f : ℕ → Frame k n m E B R} {r : ℕ} {z : Fin k → ℝ} {a : ℝ} :
    (batch f r).Root z a ↔ ∃ j < r, (f j).menu.Root z a :=
  Menu.root_batch (M:=fun j => (f j).menu) (c:=count n m) (r:=r)
    (d:=budget n m E B) (bound:=fun _ => le_rfl) (count_pos n m) (fun _ => rfl)

variable {X : Type} {s : X → Word} {k n m E B R r : X → ℕ}
    {f : ∀ x, ℕ → Frame (k x) (n x) (m x) (E x) (B x) (R x)}

theorem batch_read (hn : Space s (fun x => ones (n x)))
    (hm : Space s (fun x => ones (m x))) (hE : Short s E)
    (hB : Short s B) (hR : Short s R) (hr : Short s r)
    (h : ∀ {Y : Type} {v : Y → Word} (x : Y → X) {j : Y → ℕ},
      Space v (fun y => s (x y)) → Short v j → Read v (fun y => f (x y) (j y))) :
    Menu.Read s (fun x => batch (f x) (r x)) := by
  have dim := Short.ofUnary hn
  have cap := Short.two_pow (hm.unaryMul hn)
  have size : Short s (fun x => count (n x) (m x)) := dim.add cap.succ
  have deg : Short s (fun x => budget (n x) (m x) (E x) (B x)) :=
    hB.add (cap.mul (hB.add (dim.mul (hE.mul hB))))
  apply Menu.batch_read (M:=fun x j => (f x j).menu) hr size deg _ (fun _ _ => le_rfl)
  intro Y v x j ctx hj
  exact (h x ctx hj).menu (hn.lift x ctx) (hm.lift x ctx) (hE.lift x ctx) (hR.lift x ctx)
    (hB.lift x ctx)

#print axioms batch_read
end
end Bridge.Workspace.Triangular.Tensor.Frame
