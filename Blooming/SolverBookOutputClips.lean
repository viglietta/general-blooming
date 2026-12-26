import SolverBookOutputParts
import SolverBookWriterTrim

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 245000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clip (Interval)
open Clear (rowTrim colTrim)
variable {r δ : Ω → ℝ} (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)

structure Intervals (s : Ω → Word) (U : Ω → Type) [∀ x, Layout (U x)]
    (b : ∀ x, U x → Interval) : Prop where
  lower : Scalar (family s U) (fun y => (b y.1 y.2).l)
  upper : Scalar (family s U) (fun y => (b y.1 y.2).u)

theorem Intervals.fixed {U : Ω → Type} [∀ x, Layout (U x)] {b : Ω → Interval}
    (u : Scalar s (fun x => (b x).l)) (v : Scalar s (fun x => (b x).u)) :
    Intervals s U (fun x _ => b x) :=
  ⟨u.lift Sigma.fst (Computes.outer s (labels U)),v.lift Sigma.fst (Computes.outer s (labels U))⟩

include h ord a c

theorem rowMaterial {b : ∀ x, A (I x) → Interval}
    (u : Intervals s (fun x => A (I x)) b) :
    PageData (family s (fun x => RowFan (I x)))
      (fun y => (rowTrim (S y.1) (T y.1) (z y.1) y.2.1 (b y.1 y.2.1)).chain.face y.2.2) := by
  let d := labels (fun x => RowFan (I x))
  have t := Computes.outer s d
  have j : Computes (Computes.extend s d) (fun y => code y.2.1) := (Computes.inner s d).fst
  have k : Count (Computes.extend s d) (fun y => y.2.2.val) := (Computes.inner s d).snd
  let p := fun y : Sigma (fun x => RowFan (I x)) => (⟨y.1,y.2.1⟩ : Sigma (fun x => A (I x)))
  exact Clear.Writer.rowTrim_read (Ω:=Sigma (fun x => RowFan (I x)))
    (s:=family s (fun x => RowFan (I x))) (I:=fun y => I y.1)
    (r:=fun y => r y.1) (d:=fun y => δ y.1) (h.weaken d) (fun y => ord y.1)
    (fun y => S y.1) (fun y => T y.1) (a.lift Sigma.fst t) (i:=fun y => y.2.1) j
    (b:=fun y => b y.1 y.2.1) (u.lower.lift p (t.pair j)) (u.upper.lift p (t.pair j))
    (fun y => z y.1) (c.lift Sigma.fst t) (k:=fun y => y.2.2) k

theorem colMaterial {b : ∀ x, B (I x) → Interval}
    (u : Intervals s (fun x => B (I x)) b) :
    PageData (family s (fun x => ColFan (I x)))
      (fun y => (colTrim (S y.1) (T y.1) (z y.1) y.2.1 (b y.1 y.2.1)).chain.face y.2.2) := by
  let d := labels (fun x => ColFan (I x))
  have t := Computes.outer s d
  have j : Computes (Computes.extend s d) (fun y => code y.2.1) := (Computes.inner s d).fst
  have k : Count (Computes.extend s d) (fun y => y.2.2.val) := (Computes.inner s d).snd
  let p := fun y : Sigma (fun x => ColFan (I x)) => (⟨y.1,y.2.1⟩ : Sigma (fun x => B (I x)))
  exact Clear.Writer.colTrim_read (Ω:=Sigma (fun x => ColFan (I x)))
    (s:=family s (fun x => ColFan (I x))) (I:=fun y => I y.1)
    (r:=fun y => r y.1) (d:=fun y => δ y.1) (h.weaken d) (fun y => ord y.1)
    (fun y => S y.1) (fun y => T y.1) (a.lift Sigma.fst t) (j:=fun y => y.2.1) j
    (b:=fun y => b y.1 y.2.1) (u.lower.lift p (t.pair j)) (u.upper.lift p (t.pair j))
    (fun y => z y.1) (c.lift Sigma.fst t) (k:=fun y => y.2.2) k

#print axioms rowMaterial
#print axioms colMaterial
end TriangleTree.Book.Output
