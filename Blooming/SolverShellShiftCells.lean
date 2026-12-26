import SolverShellShiftBladeData
import SolverShellShiftSlots

noncomputable section
namespace FreeNet.Distributed.Twelve
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

namespace Board
variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I} {r : ℝ}
    (B : Board Z r) (l : Row I) (k : Col I)

theorem shift_plain : B.shift l k = ordinaryOffset r ↔ ¬ Z.P.guard l k := by
  by_cases h : Z.P.guard l k
  · have t := (B.smallWall l k h).1
    rw [shift,ite_eq_left h]
    exact iff_of_false (by unfold ordinaryOffset; linarith only [t,pow_pos B.small.pos 44])
      (fun v => v h)
  exact iff_of_true (by rw [shift,ite_eq_right h]) h

theorem left_active : k ∈ (B.leftStrip l).active ↔
    (entry I l k).isSome = true ∨ Z.P.guard l k := by
  simp only [leftStrip,GuardSlots.Plan.totalL,used,Finset.mem_union,Finset.mem_filter,
    Finset.mem_univ,true_and,entry]

theorem right_active : l ∈ (B.rightStrip k).active ↔
    (entry I l k).isSome = true ∨ Z.P.guard l k := by
  simp only [rightStrip,GuardSlots.Plan.totalR,GuardSlots.rightUsed,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and,entry]
end Board

namespace ShellScale.Code.Slot
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r D : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {l : ∀ x, Row (I x)} {k : ∀ x, Col (I x)}
  (u : Slot s Z (fun x => .inl (l x))) (v : Slot s Z (fun x => .inr (k x)))
  (S : ∀ x, Scale (I x) (r x) (D x))
  (a : Scalar s r) (d : Scalar s D)
  (p : Count s (fun x => (Z x).rowNum (l x)))
  (q : Count s (fun x => (Z x).colNum (k x)))
  (t : Computes s (fun x => [(entry (I x) (l x) (k x)).isSome]))

include u v a d p q t

theorem cellL
    (lo : Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).lo))
    (hi : Scalar s (fun x => (sndBand (entry (I x) (l x) (k x))).hi))
    (sing : Flag s (fun x => (sndBand (entry (I x) (l x) (k x))).lo =
      (sndBand (entry (I x) (l x) (k x))).hi)) :
    CellData s (r:=r) (fun x => ((Z x).board (S x)).leftStrip (l x)) k := by
  have g := Flag.ofTest (Slot.guard u v)
  have h := g.neg.iff (fun x => (((Z x).board (S x)).shift_plain (l x) (k x)).symm)
  exact ⟨Slot.left u v S a d p q lo hi,⟨_,q,fun _ => rfl⟩,
    ((Flag.bit t).either g).iff fun x => (Board.left_active ((Z x).board (S x)) (l x) (k x)).symm,h.both sing⟩

theorem cellR
    (lo : Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).lo))
    (hi : Scalar s (fun x => (fstBand (entry (I x) (l x) (k x))).hi))
    (sing : Flag s (fun x => (fstBand (entry (I x) (l x) (k x))).lo =
      (fstBand (entry (I x) (l x) (k x))).hi)) :
    CellData s (r:=r) (fun x => ((Z x).board (S x)).rightStrip (k x)) l := by
  have g := Flag.ofTest (Slot.guard u v)
  have h := g.neg.iff (fun x => (((Z x).board (S x)).shift_plain (l x) (k x)).symm)
  exact ⟨Slot.right u v S a d p q lo hi,⟨_,p,fun _ => rfl⟩,
    ((Flag.bit t).either g).iff fun x => (Board.right_active ((Z x).board (S x)) (l x) (k x)).symm,h.both sing⟩

#print axioms cellL
#print axioms cellR
end ShellScale.Code.Slot
end FreeNet.Distributed.Twelve
