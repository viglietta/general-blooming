import SolverAssembleWhole
import SolverPairedJoin

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

open Bridge
set_option synthInstance.maxHeartbeats 100000
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
    {i j : ∀ x, Tile (I x)}

private def Joined (s : Ω → Word) {r D : Ω → ℝ} (Z : ∀ x, Scheme (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (i j : ∀ x, Tile (I x)) : Prop :=
  ∀ e : ∀ x, (Z x).link (i x) (j x),
    Read s (fun x => faceAt (Z x) (S x) (i x)) (fun x => originAt (Z x) (S x) (i x))
      (fun x => Scheme.Joints.parentEdge (Z x) (S x) (e x)) ∧
    Read s (fun x => faceAt (Z x) (S x) (j x)) (fun x => originAt (Z x) (S x) (j x))
      (fun x => Scheme.Joints.childEdge (Z x) (S x) (e x))

theorem Known.scene (a : Known s B) : Scene s B := by
  have eq (x) : (B x).Z = schedule a.law x := congrFun a.eq x
  refine ⟨a.data, Serial.tiles a.read,fun i b => a.whole (i:=i) b,
    fun i b => Serial.rootFlag a.read (j:=i) b,?_,?_,?_⟩
  · intro i j b c
    simp only [eq]
    exact Serial.linkFlag a.read a.law (i:=i) (j:=j) b c
  · intro j c e
    unfold TileCode
    simp only [eq]
    exact Serial.parentCode a.read a.law (j:=j) c e
  · intro i j b c
    change Joined s (fun x => (B x).Z) (fun x => (B x).S) i j
    rw [a.eq]
    exact fun e => Paired.join a.read a.law (fun x => (B x).S) a.data.radius (i:=i) (j:=j) b c e

theorem Known.platform (a : Known s B) : Platform s B :=
  fun f t => (a.lift f t).scene

#print axioms Known.platform
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
