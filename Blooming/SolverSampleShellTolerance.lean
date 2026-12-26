import SolverSampleShellBounded

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels Listed)
open Output (family)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

variable {X : Type} {s : X → Word} {n : X → ℕ}

open Comparisons Comparisons.Wing

theorem PhaseData.allowance {φ : X → ℝ} (a : PhaseData s φ)
    (b : ∀ x, 0 < Real.sin (φ x)) (c : ∀ x, -(19/100) ≤ Real.cos (φ x)) :
    Allowance s (fun x t => Aperture t (φ x)) := by
  have w : Allowance s (fun x t => t ≤ Real.sin (φ x)) :=
    Allowance.of_read a.sin b (fun _ _ _ h => h)
  exact ((Allowance.small s).both w).mono (fun x _ h => ⟨h.1,h.2,c x⟩)

namespace Template.Read
variable {k : X → ℕ} {I : ∀ x, SingleCut.Instance (k x)}
    {M : ∀ x, Template (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (a : Read s M)
include h a

theorem row_allowance : Allowance s (fun x t => ∀ i,
    ((M x).row i).shape.Fits t ∧ Aperture t ((M x).ψ i)) := by
  have l : Listed s (fun x => A (I x)) := (Serial.board h).1
  exact Allowance.every l (R:=fun x i t =>
    ((M x).row i).shape.Fits t ∧ Aperture t ((M x).ψ i))
    (a.rows.shape.allowance.both (a.row.allowance
      (fun y => ((M y.1).rows y.2).sine) (fun y => ((M y.1).rows y.2).back)))

theorem col_allowance : Allowance s (fun x t => ∀ j,
    ((M x).col j).shape.Fits t ∧ Aperture t ((M x).χ j)) := by
  have l : Listed s (fun x => B (I x)) := (Serial.board h).2.1
  exact Allowance.every l (R:=fun x j t =>
    ((M x).col j).shape.Fits t ∧ Aperture t ((M x).χ j))
    (a.cols.shape.allowance.both (a.col.allowance
      (fun y => ((M y.1).cols y.2).sine) (fun y => ((M y.1).cols y.2).back)))

theorem slack :
    ∃ b : X → ℝ, Scalar s b ∧ ∀ x, 0 < b x ∧ ∀ t, 0 < t → t ≤ b x → (M x).Fits t := by
  have u := a.west.shape.allowance.both a.east.shape.allowance
  have v := (a.row_allowance h).both (a.col_allowance h)
  have l := a.spine.allowance (fun x => (M x).seam.sine) (fun x => (M x).seam.back)
  change Allowance s (fun x t => (M x).Fits t)
  refine (u.both (l.both v)).mono ?_
  rintro x t ⟨⟨w,e⟩,k,p,q⟩
  exact ⟨w,e,fun i => (p i).1,fun j => (q j).1,k,fun i => (p i).2,fun j => (q j).2⟩

#print axioms slack
end Template.Read
end TriangleTree.Book.Jacket
