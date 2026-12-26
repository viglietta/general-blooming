import SolverBookOutputChoice
import SolverBookQuota
import SolverFanTagPrivate

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clear.Order.Layout (build)
open Crossing (BoardSize)
open FiniteDrawing
open SaddleShell (ContactPolicy)

variable {r : Ω → ℝ}
  (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
  (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
  (b : ∀ x, BoardSize (I x) (r x) (bound (I x)))
  (a : Scalar s r)

def triangular (p : Binary.File) :=
  ∀ l ∈ p, l.length = 3 ∧ l.Nodup ∧
    (l.map (fun j => (Binary.coords j).1)).Nodup ∧
    (l.map (fun j => (Binary.coords j).2)).Nodup

theorem open_pos {n : ℕ} {w : ℝ} (j : Space w n) (m : ℕ) : 0 < w^m := pow_pos j.pos m

include h ord a

theorem triangle_machine :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, ∃ p,
      Physical.Drawing.decodeFile (u (s x)) = some p ∧
      Nonempty (Same (Paired.contents (decodeRows p))
        (data ((build (I x) (S x) (T x)).start (S x) (T x) (b x).modest (r x^140))
          ((build (I x) (S x) (T x)).stop (S x) (T x) (b x).modest))) ∧
      triangular p ∧
      (∀ q : ContactPolicy, ∀ y : Bool, Occurrence.Affine.onWord q y (u (s x)) ↔
        ExplicitFile.feasible
          (data ((build (I x) (S x) (T x)).start (S x) (T x) (b x).modest (r x^140))
            ((build (I x) (S x) (T x)).stop (S x) (T x) (b x).modest)) q y) := by
  have st : ∀ x, 0 < r x^140 := fun x => open_pos (S x) 140
  let W := builtPlan (I:=I) (r:=r) (t:=fun x => r x^140)
    (δ:=fun x => Crossing.paint (I x) (r x)) S T (fun x => (b x).modest) h ord a (paint_read h a) (a.pow 140)
    st (fun _ => le_rfl)
  have p := fun x => built_proper (I x) (S x) (T x) (b x).modest (r x^140)
  exact W.triangles (fun x => (p x).1) (fun x => (p x).2)

#print axioms triangle_machine
end TriangleTree.Book.Output
