import SolverTriangularSerialWitness
import SolverTriangularSerialBands
import DividerOrigin

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 512

open Bridge
open Source.Marked (Edges Gates net)
open ForkRelay (owner Uses Link slot)
open ForkTransfer (E V G)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

open BitGrid

theorem position (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Rows (I x)}
    (b : Computes s (fun x => code (j x))) :
    Reads s (fun x => (padded (I x)).selectors (init (I x)) (j x)) := by
  have u := findWire h ord (j:=j) b 1 (by decide) true
  have v := findWire h ord (j:=j) b 2 (by decide) true
  have w := findWire h ord (j:=j) b 1 (by decide) false
  have a := Reads.const s (2 : ℝ)
  apply (Reads.cond u (Reads.const s (-2:ℝ)) (Reads.cond v (Reads.const s 0)
    (Reads.cond w a (Reads.const s 0)))).change
  intro x
  have e := parking ((padded (I x)).gate (j x))
    ((padded (I x)).inward (init (I x)) (j x))
    (GuardPadding.simple (G (I x)) _ _ (ForkTransfer.hs (I x)) _)
  simpa [Network.selectors] using e.symm

theorem leftSignal (h : Computes s (fun x => NCLWord.encode (I x)))
    {l : ∀ x, Row (I x)} (a : Computes s (fun x => code (l x))) :
    Reads s (fun x => readL (home (I x)) (l x)) := by
  apply leftCases (I:=I) (i:=l) a (fun x => readL (home (I x)))
  · intro Y t r e i d
    exact (Reads.bit (bitReader (h.lift r e) (q:=i) d)).map
      (fun b => if b then (2:ℝ) else -2)
  · intro Y t r e i d
    exact Reads.const t 0
  · intro j
    fin_cases j <;> exact Reads.const s 0

theorem rightSignal (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {k : ∀ x, Col (I x)}
    (b : Computes s (fun x => code (k x))) :
    Reads s (fun x => readR (home (I x)) (k x)) := by
  apply rightCases (I:=I) (i:=k) b (fun x => readR (home (I x)))
  · intro Y t r e j d
    exact position (h.lift r e) (fun y => ord (r y)) (j:=j) d
  · intro Y t r e i d
    exact Reads.const t 0
  · intro j
    fin_cases j <;> exact Reads.const s 0

private theorem smallPark {A : Type} (g : Gate A) (f : A → Prop) : Height 1 (g.park f) := by
  cases g <;> simp only [Gate.park]
  all_goals try split_ifs
  all_goals first | exact Height.two | exact Height.two.neg | exact Height.zero.mono (by decide)

theorem homeL (h : Computes s (fun x => NCLWord.encode (I x)))
    {l : ∀ x, Row (I x)} (a : Computes s (fun x => code (l x))) :
    Scalar s (fun x => readL (home (I x)) (l x)) := by
  apply (leftSignal h (l:=l) a).scalar (k:=1)
  intro x
  rcases l x with (i|i)|_|_|_|_|_
  · change Height 1 (if init (I x) i then 2 else -2)
    split
    · exact Height.two
    · exact Height.two.neg
  all_goals exact Height.zero.mono (by decide)

theorem homeR (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {k : ∀ x, Col (I x)}
    (b : Computes s (fun x => code (k x))) :
    Scalar s (fun x => readR (home (I x)) (k x)) := by
  apply (rightSignal h ord (k:=k) b).scalar (k:=1)
  intro x
  rcases k x with (j|j)|_|_|_
  · exact smallPark ((padded (I x)).gate j) ((padded (I x)).inward (init (I x)) j)
  all_goals exact Height.zero.mono (by decide)

#print axioms homeL
#print axioms homeR
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
