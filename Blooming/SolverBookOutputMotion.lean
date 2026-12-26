import SolverBookWriterPages
import SolverBookOutputLocation
import SolverBookOutputParts

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clear (Key ambient first finish)
open Clear.Writer (Both)
variable {r t : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (a : Scalar s r) (w : Scalar s t) (l : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140)
    {f : ∀ x, Body (I x) → Face} (p : Parts s I f)

include h ord a p

include w l m in
theorem rowPoses :
    Both (Ω:=Sigma (fun x => RowFan (I x))) (I:=fun y => I y.1) (family s (fun x => RowFan (I x)))
      (fun y => S y.1) (fun y => T y.1) (fun y => t y.1)
      (fun y => .inl (some y.2.1)) (fun y => f y.1 (.inl (.inl y.2))) := by
  let d := labels (fun x => RowFan (I x))
  have z := Computes.outer s d
  have i : Computes (Computes.extend s d) (fun y => code y.2.1) := (Computes.inner s d).fst
  exact Clear.Writer.leftBlade (h.weaken d) (fun y => ord y.1) (fun y => S y.1) (fun y => T y.1)
    (a.lift Sigma.fst z) (i:=fun y => y.2.1) i (w.lift Sigma.fst z)
    (fun y => l y.1) (fun y => m y.1) p.row

theorem colPoses :
    Both (Ω:=Sigma (fun x => ColFan (I x))) (I:=fun y => I y.1) (family s (fun x => ColFan (I x)))
      (fun y => S y.1) (fun y => T y.1) (fun y => t y.1)
      (fun y => .inr (some y.2.1)) (fun y => f y.1 (.inl (.inr y.2))) := by
  let d := labels (fun x => ColFan (I x))
  have z := Computes.outer s d
  have j : Computes (Computes.extend s d) (fun y => code y.2.1) := (Computes.inner s d).fst
  exact Clear.Writer.rightBlade (h.weaken d) (fun y => ord y.1) (fun y => S y.1) (fun y => T y.1)
    (a.lift Sigma.fst z) (j:=fun y => y.2.1) j p.col

include w l m in
theorem sides :
    Parts s I (fun x => initial (S x) (T x) (t x) (f x)) ∧
      Parts s I (fun x => target (S x) (T x) (f x)) := by
  have u := rowPoses h ord S T a w l m p
  have v := colPoses (t:=t) h ord S T a p
  have x := Clear.Writer.left h ord S T a w l m p.left
  have y := Clear.Writer.right (I:=I) (t:=t) S T p.right
  let d := labels (fun x => RowPages (I x))
  have z := Computes.outer s d
  have g := Clear.Writer.left (h.weaken d) (fun y => ord y.1) (fun y => S y.1) (fun y => T y.1)
    (a.lift Sigma.fst z) (w.lift Sigma.fst z) (fun y => l y.1) (fun y => m y.1) p.rowPages
  have k := Clear.Writer.right (Ω:=Sigma (fun x => ColPages (I x)))
    (I:=fun y => I y.1) (t:=fun y => t y.1) (fun y => S y.1) (fun y => T y.1) p.colPages
  exact ⟨⟨u.start,v.start,x.start,y.start,g.start,k.start⟩,
    ⟨u.stop,v.stop,x.stop,y.stop,g.stop,k.stop⟩⟩

#print axioms sides
end TriangleTree.Book.Output
