import SolverPairedLabelCost

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge DividerSpine
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (a : Scalar s r)
include h a

theorem tile_codes {j : ∀ x, Tile (I x)} (w : Computes s (fun x => Serial.code (j x))) :
    PairCost s (fun x => codes (schedule ord x) (S x) (j x)) := by
  let L := fun x => DividerTree.Support (groups (I x))
  let R := fun x => Blade (I x)
  apply PairCost.bySum (A:=L) (C:=R) (v:=j) w (fun x => codes (schedule ord x) (S x))
  · let c := Serial.labels L
    exact support_codes (I:=fun y : Sigma L => I y.1) (p:=fun y => y.2) (h.weaken c)
      (fun y => ord y.1) (fun y => S y.1) (a.lift Sigma.fst (Computes.outer s c))
      (Computes.inner s c)
  · let c := Serial.labels R
    exact blade_codes (I:=fun y : Sigma R => I y.1) (p:=fun y => y.2) (h.weaken c)
      (fun y => ord y.1) (fun y => S y.1) (a.lift Sigma.fst (Computes.outer s c))
      (Computes.inner s c)

theorem join {i j : ∀ x, Tile (I x)} (_b : Computes s (fun x => Serial.code (i x)))
    (c : Computes s (fun x => Serial.code (j x)))
    (e : ∀ x, (schedule ord x).link (i x) (j x)) :
    Read s (fun x => faceAt (schedule ord x) (S x) (i x))
      (fun x => originAt (schedule ord x) (S x) (i x))
      (fun x => Scheme.Joints.parentEdge (schedule ord x) (S x) (e x)) ∧
    Read s (fun x => faceAt (schedule ord x) (S x) (j x))
      (fun x => originAt (schedule ord x) (S x) (j x))
      (fun x => Scheme.Joints.childEdge (schedule ord x) (S x) (e x)) := by
  have d := (tile_codes h ord S a (j:=j) c).change (fun x => codes_eq (schedule ord x) (S x) (e x))
  exact ⟨d.one,d.two⟩

#print axioms join
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
