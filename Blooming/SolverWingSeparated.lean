import SolverWingWidth
import SolverWingPaint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 130000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open SaddleMount.AcyclicStress

private theorem mass_of_margin {E L R : Type} [Fintype E] (G : Guards E L R)
    (s : 0 < r) (m : 4*r ≤ min G.margin (1/4)) (e : E) : r ≤ G.p e := by
  have l : (1:ℝ) ≤ G.d := by exact_mod_cast G.length
  have v : G.margin ≤ G.ρ :=
    div_le_self G.pos.le (by linarith only [l])
  have u := m.trans (min_le_left _ _)
  exact (show r ≤ G.margin by linarith only [u,s]).trans (v.trans (G.floor e))

theorem fraction (b : BoardSize I r H) (e : Edge (links I)) : r ≤ (plan I).p e :=
  mass_of_margin (plan I) b.pos b.slack_scale e

def Separated {n : ℕ} (r : ℝ) (C : Balance.Chain n) := ∀ i < n, r ≤ C.w i

private theorem left_floor {E L R : Type} [Fintype E] {n : ℕ}
    (G : Guards E L R) (e : L ≃ Fin n) (S : Space r n) (u : ∀ x, r ≤ G.p x) :
    Separated r ((Book.Attach.left G e).track S (sign .left)) :=
  fun _ h => minimum_mass (Book.Attach.left G e) u h

private theorem right_floor {E L R : Type} [Fintype E] {n : ℕ}
    (G : Guards E L R) (e : R ≃ Fin n) (S : Space r n) (u : ∀ x, r ≤ G.p x) :
    Separated r ((Book.Attach.right G e).track S (sign .right)) :=
  fun _ h => minimum_mass (Book.Attach.right G e) u h

theorem row_mass (S : Space r (Fintype.card (A I))) (b : BoardSize I r H) :
    Separated r (leftChain (K:=I) S) :=
  left_floor (plan I) (orderL I) S (fraction (I:=I) b)

theorem col_mass (T : Space r (Fintype.card (B I))) (b : BoardSize I r H) :
    Separated r (rightChain (K:=I) T) :=
  right_floor (plan I) (orderR I) T (fraction (I:=I) b)

#print axioms row_mass
#print axioms col_mass
end TriangleTree.Crossing
