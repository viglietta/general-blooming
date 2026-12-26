import PrecisionTheorem

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.NumericInput
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge PairedInteger PairedInteger.Radical
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.EffectivePlane
open Comparisons Comparisons.Wing Comparisons.Pattern Book.Attach Scale
open Crossing.Canonical
open scoped Classical
set_option maxHeartbeats 560000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}


open Attach.AxisChart SaddleKin
open Numeric.TriangleTree.SmallTest (OnSites)

theorem basis_time {r : X → ℝ} {a b : X → V} (D : ∀ x, Data (r x) (a x) (b x))
    (v : Tame s r) (l : Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData s a) (h : Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData s b) :
    Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.FrameData s (fun x => frame (D x)) := by
  have t := v.pow 10
  have z : Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData s (fun x => qDir (r x^10)) :=
    ⟨t,t.neg,(Tame.one s).neg⟩
  have w := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.minus h l
  exact ⟨l,Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.scale z ((Tame.one s).div (Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.square z).sqrt),
    Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.scale w ((Tame.one s).div (Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.square w).sqrt)⟩

theorem forward_time {r : X → ℝ} {a b : X → V} (D : ∀ x, Data (r x) (a x) (b x))
    {p : X → SaddleShell.Point}
    (z : Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.FrameData s (fun x => frame (D x))) (u : Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Spatial s p) :
    Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Spatial s (fun x => forward (D x) (p x)) := by
  have j := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.FrameData.localize z u
  exact ⟨Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.thd j,Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.fst j,Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.snd j⟩

theorem axis_time (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) :
    Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Paired.FrameData s (fun x => frame (system (I x))) := by
  have a := Numeric.TriangleTree.Crossing.Canonical.chosen h
  have L := fun x => Crossing.Canonical.left (I x)
  have R := fun x => Crossing.Canonical.right (I x)
  have k := Numeric.TriangleTree.Book.Clear.Writer.leftFoot h ord L a
  have j := Numeric.TriangleTree.Book.Clear.Writer.rightFoot h R a
  exact basis_time (fun x => system (I x)) a k j

theorem position_time (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) {p : ∀ x, Casing.Site (I x) → SaddleShell.Point}
    (u : OnSites s p) :
    OnSites s (fun x => forward (system (I x)) ∘ p x) := by
  let A := fun x => Casing.Site (I x)
  have z := axis_time (I:=fun y : Σ x, A x => I y.1)
    (h.weaken (Serial.labels A)) (fun y => ord y.1)
  exact forward_time (fun y : Σ x, A x => system (I y.1)) (p:=fun y => p y.1 y.2) z u

#print axioms position_time
end TriangleTree.Book.Jacket.Repaired.NumericInput
end
