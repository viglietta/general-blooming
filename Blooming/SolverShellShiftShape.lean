import SolverShellShiftTally
import SolverShellShiftVector
import PolygonBoundaryLabels

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddlePolygon SaddlePolygon.Boundary
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word}
  {K : Ω → Set Point} {P : ∀ x, Outline (K x)} {i : ∀ x, (P x).Vertex}

private theorem nextNum {n : ℕ} (j : Fin (n+1)) :
    (j+1).val = if j.val = n then 0 else j.val+1 := by
  rw [Fin.val_add_one]
  by_cases h : j = Fin.last n
  · rw [h,Fin.val_last,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right h,ite_eq_right (show j.val ≠ n from fun e => h (Fin.ext e))]

private theorem prevNum {n : ℕ} (j : Fin (n+1)) :
    (j-1).val = if j.val = 0 then n else j.val-1 := by
  have u := nextNum (j-1)
  rw [sub_add_cancel] at u
  split_ifs at * <;> omega

theorem Count.nextIndex {n : Ω → ℕ} (h : Count s (fun x => n x + 1))
    (j : ∀ x, Fin (n x+1)) (w : Count s (fun x => (j x).val)) :
    Count s (fun x => (j x + 1).val) := by
  have b : Count s n := (Count.sub h (Count.const s 1)).change fun _ => by simp
  exact (Count.branch (Count.eq w b) (Count.const s 0) (Count.add w (Count.const s 1))).change
    fun x => congrArg Bridge.Emit.ones (nextNum (j x)).symm

theorem Count.prevIndex {n : Ω → ℕ} (h : Count s (fun x => n x + 1))
    (j : ∀ x, Fin (n x+1)) (w : Count s (fun x => (j x).val)) :
    Count s (fun x => (j x - 1).val) := by
  have b : Count s n := (Count.sub h (Count.const s 1)).change fun _ => by simp
  exact (Count.branch (Count.eq w (Count.const s 0)) b (Count.sub w (Count.const s 1))).change
    fun x => congrArg Bridge.Emit.ones (prevNum (j x)).symm

structure ShapeData (s : Ω → Word) {K : Ω → Set Point} (P : ∀ x, Outline (K x))
    (i : ∀ x, (P x).Vertex) : Prop where
  size : Count s (fun x => (P x).n (i x) + 1)
  corners : PointData (Count.overFin s (fun x => (P x).n (i x) + 1))
    (fun y => ((P y.1).labels (i y.1) y.2).val)

namespace ShapeData
variable (h : ShapeData s P i)
include h

theorem atIndex {Y : Type} {u : Y → Word} (f : Y → Ω) (g : Computes u (fun y => s (f y)))
    (j : ∀ y, (P (f y)).Index (i (f y))) (w : Count u (fun y => (j y).val)) :
    PointData u (fun y => ((P (f y)).labels (i (f y)) (j y)).val) :=
  ⟨h.corners.fst.lift (fun y => ⟨f y,j y⟩) (g.pair w),
   h.corners.snd.lift (fun y => ⟨f y,j y⟩) (g.pair w)⟩

theorem lift {Y : Type} {u : Y → Word} (f : Y → Ω) (g : Computes u (fun y => s (f y))) :
    ShapeData u (fun y => P (f y)) (fun y => i (f y)) := by
  let c := Computes.num (n:=fun y => (P (f y)).n (i (f y))+1)
  exact ⟨h.size.lift f g,h.atIndex (fun z : Σ y, (P (f y)).Index (i (f y)) => f z.1) (g.weaken c)
    (fun z => z.2) (Computes.inner u c)⟩

variable (j : ∀ x, (P x).Index (i x)) (w : Count s (fun x => (j x).val))
include w
theorem read : PointData s (fun x => ((P x).labels (i x) (j x)).val) :=
  h.atIndex id (Computes.source s) j w

theorem readNext : PointData s (fun x => ((P x).labels (i x) (j x+1)).val) :=
  h.read (fun x => j x+1) (Count.nextIndex h.size j w)

theorem readPrev : PointData s (fun x => ((P x).labels (i x) (j x-1)).val) :=
  h.read (fun x => j x-1) (Count.prevIndex h.size j w)

#print axioms readNext
#print axioms readPrev
end ShapeData
end FreeNet.Distributed.Twelve.ShellScale.Code
