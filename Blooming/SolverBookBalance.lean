import SolverBookScaled

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Balance.Zigzag

variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n m : ℕ} {r s u : ℝ}
    (G : Guards E L R) (e : L ≃ Fin n) (f : R ≃ Fin m)
    (S : Space r n) (T : Space r m) (p : s*s = 1) (q : u*u = 1)

def model : Machine E L R (Cut n) (Cut m) :=
  Balance.machine G (build e (Balance.left G (doubled e r s)) (spread e S p))
    (build f (Balance.right G (doubled f r u)) (spread f T q))

theorem axisL (j : Cut n) (i : L) :
    (model G e f S T p q).A.axis j i = 2 * lever e ((Attach.left G e).track S p) j i :=
  double_axis e (Attach.left G e) S p (Balance.left G (doubled e r s))
    (fun i => (ranked_mass e G.l G.p i).symm) (fun _ => rfl) (spread e S p) j i

theorem axisR (j : Cut m) (i : R) :
    (model G e f S T p q).B.axis j i = 2 * lever f ((Attach.right G f).track T q) j i :=
  double_axis f (Attach.right G f) T q (Balance.right G (doubled f r u))
    (fun i => (ranked_mass f G.r G.p i).symm) (fun _ => rfl) (spread f T q) j i

theorem model_gap (α : Cut n → ℝ) (β : Cut m → ℝ) (z : ℝ) (t : E) :
    (model G e f S T p q).gap α β z t =
      2*(SaddleMount.AcyclicStress.lift (lever e ((Attach.left G e).track S p)) α (G.l t) +
        SaddleMount.AcyclicStress.lift (lever f ((Attach.right G f).track T q)) β (G.r t)) - z := by
  rw [Machine.gap,mul_add]
  simp only [SaddleMount.AcyclicStress.lift,axisL,axisR,mul_sum,mul_left_comm (2:ℝ)]
  rfl

#print axioms model_gap
end TriangleTree.Book.Attach
