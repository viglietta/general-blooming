import SolverShellShiftSpotCost
import SolverShellShiftCellSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open DividerSpine (before)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r D : Ω → ℝ}
    (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Scale (I x) (r x) (D x)) (a : Scalar s r)
include h a

theorem countParentL (i : ∀ x, Fin (groups (I x))) (u : Count s (fun x => (i x).val))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) (before false (i x))).outline.Vertex)
    (e : ∀ x, (v x).val = ((schedule ord x).rowCuts (S x)).beginPoint false (i x)) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) (before false (i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (before false (i x))) (v x)) := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have w := z.leftSpot o S a u (z.rowSeam o S u)
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).parent_left_index (S x) (i x) (v x) (e x)).symm

theorem countParentR (i : ∀ x, Fin (groups (I x))) (u : Count s (fun x => (i x).val))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) (before true (i x))).outline.Vertex)
    (e : ∀ x, (v x).val = ((schedule ord x).colCuts (S x)).endPoint true (i x)) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) (before true (i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (before true (i x))) (v x)) := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have w := z.rightSpot o S a u (z.colSeam o S u)
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).parent_right_index (S x) (i x) (v x) (e x)).symm

theorem countChildL (i : ∀ x, Fin (groups (I x))) (u : Count s (fun x => (i x).val))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) (some (false,i x))).outline.Vertex)
    (e : ∀ x, (v x).val = ((schedule ord x).rowCuts (S x)).endPoint false (i x)) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) (some (false,i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (some (false,i x))) (v x)) := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have w := Count.add (z.wing o S a i u false).2.length (Count.const s 1)
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).child_left_index (S x) (i x) (v x) (e x)).symm

omit h a in
theorem countChildR (i : ∀ x, Fin (groups (I x)))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) (some (true,i x))).outline.Vertex)
    (e : ∀ x, (v x).val = ((schedule ord x).colCuts (S x)).beginPoint true (i x)) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) (some (true,i x))).outline.ordinal
      ((schedule ord x).supportHead (S x) (some (true,i x))) (v x)) := by
  have w := Count.const s 0
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).child_right_index (S x) (i x) (v x) (e x)).symm

theorem countMountL (l : ∀ x, Row (I x)) (u : Computes s (fun x => Serial.code (l x)))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) ((schedule ord x).D.mount (.inl (l x)))).outline.Vertex)
    (e : ∀ x, (v x).val = (schedule ord x).rowPoint (S x) (l x) (1/2)) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) ((schedule ord x).D.mount (.inl (l x)))).outline.ordinal
      ((schedule ord x).supportHead (S x) ((schedule ord x).D.mount (.inl (l x)))) (v x)) := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have v₀ := Slot.rowLayer (Z:=schedule ord) (l:=l) (z.left o (l:=l) u)
  have q := Count.sub (z.rowNum o (l:=l) u) (Count.const s 1)
  have j := Count.mul (Count.const s 2) (Count.sub q (z.rowStart o S v₀))
  have w := z.leftSpot o S a v₀ j
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).mount_left_index (S x) (l x) (v x) (e x)).symm

theorem countMountR (k : ∀ x, Col (I x)) (u : Computes s (fun x => Serial.code (k x)))
    (v : ∀ x, ((schedule ord x).baseSheet (S x) ((schedule ord x).D.mount (.inr (k x)))).outline.Vertex)
    (e : ∀ x, (v x).val = (schedule ord x).colPoint (S x) (k x) (-(1/2))) :
    Count s (fun x => ((schedule ord x).baseSheet (S x) ((schedule ord x).D.mount (.inr (k x)))).outline.ordinal
      ((schedule ord x).supportHead (S x) ((schedule ord x).D.mount (.inr (k x)))) (v x)) := by
  have z := addressBook h
  let o := fun x => (ord x).blocks
  have v₀ := Slot.colLayer (Z:=schedule ord) (m:=k) (z.right o (k:=k) u)
  have q := Count.sub (z.colNum o (k:=k) u) (Count.const s 1)
  have j := Count.mul (Count.const s 2) (Count.sub q (z.colStart o S v₀))
  have w := z.rightSpot o S a v₀ j
  exact w.change fun x => congrArg Bridge.Emit.ones
    ((schedule ord x).mount_right_index (S x) (k x) (v x) (e x)).symm

#print axioms countParentL
#print axioms countParentR
#print axioms countChildL
#print axioms countChildR
#print axioms countMountL
#print axioms countMountR
end FreeNet.Distributed.Twelve.ShellScale.Code
