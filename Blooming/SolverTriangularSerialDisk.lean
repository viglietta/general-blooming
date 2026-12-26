import SolverTriangularSerialSwing
import SolverTriangularSerialDiskCases
import SolverTriangularSerialHome
import SolverShellShiftBladeSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 512

open Paired Bridge DividerTree
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
variable {r D σ : Ω → ℝ}

theorem bladeReader (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {j : ∀ x, Blade (I x)}
    (u : Computes s (fun x => code (j x)))
    (S : ∀ x, Scale (I x) (r x) (D x)) (hr : Scalar s r) (hD : Scalar s D) :
    Disk s (schedule ord) S σ (fun x => .inr (j x)) := by
  let A := fun x => Row (I x)
  let B := fun x => Col (I x)
  apply diskCases (A:=A) (B:=B) (v:=j) (Z:=schedule ord) (S:=S) (σ:=σ)
    u (fun _ => Sum.inr)
  · have w := Computes.outer s (labels A)
    have v := Computes.inner s (labels A)
    have d := readBladeL (l:=fun y => y.2) (h.weaken (labels A)) (fun y => ord y.1)
      (fun y => S y.1) (hr.lift Sigma.fst w) (hD.lift Sigma.fst w) v
    exact Disk.bladeL (Z:=fun y : Sigma A => schedule ord y.1) (S:=fun y => S y.1)
      (l:=fun y => y.2) d.rail (homeL (h.weaken (labels A)) (l:=fun y => y.2) v)
  · have w := Computes.outer s (labels B)
    have v := Computes.inner s (labels B)
    have d := readBladeR (k:=fun y => y.2) (h.weaken (labels B)) (fun y => ord y.1)
      (fun y => S y.1) (hr.lift Sigma.fst w) (hD.lift Sigma.fst w) v
    exact Disk.bladeR (Z:=fun y : Sigma B => schedule ord y.1) (S:=fun y => S y.1)
      (k:=fun y => y.2) d.rail (homeR (h.weaken (labels B)) (fun y => ord y.1)
        (k:=fun y => y.2) v)

theorem disk (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {t : ∀ x, Tile (I x)}
    (u : Computes s (fun x => code (t x)))
    (S : ∀ x, Scale (I x) (r x) (D x)) (hr : Scalar s r) (hD : Scalar s D)
    (ha : Angle s σ) : Disk s (schedule ord) S σ t := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  apply diskCases (A:=A) (B:=B) (v:=t) (Z:=schedule ord) (S:=S) (σ:=σ)
    u (fun _ i => i)
  · have w := Computes.outer s (labels A)
    have p := hr.lift Sigma.fst w
    have a : Angle (Computes.extend s (labels A)) (fun y => σ y.1) :=
      ⟨ha.c.lift Sigma.fst w,ha.u.lift Sigma.fst w⟩
    have q := h.weaken (labels A)
    have c := (chains q (fun y => S y.1) p).1
    have d := supportReader q (fun y => ord y.1) (fun y => S y.1) p
      (p:=fun y => y.2) (Computes.inner s (labels A))
    exact Disk.support (Z:=fun y : Sigma A => schedule ord y.1)
      (S:=fun y => S y.1) (p:=fun y => y.2) p a c d
  · have w := Computes.outer s (labels B)
    exact bladeReader (h.weaken (labels B)) (fun y => ord y.1) (j:=fun y => y.2)
      (Computes.inner s (labels B)) (fun y => S y.1) (hr.lift Sigma.fst w) (hD.lift Sigma.fst w)

#print axioms disk
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
