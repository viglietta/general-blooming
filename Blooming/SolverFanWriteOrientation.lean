import SolverFanWritePolygon
import SolverPairedAngles
import SolverBookOutputChoice

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}

namespace Polygon
variable {P : ∀ x, Polygon (n x)}

theorem orientation {m : ℕ} (Q : Polygon m) :
    let d := turn2 (Q.p 0) (Q.p (0+1)) (Q.p (0-1))
    |d| / d = sign Q.clockwise := by
  have e : (0:Fin (m+1))-1 ≠ 0 := fun h =>
    Q.next (0-1) (h.trans (sub_add_cancel 0 1).symm)
  have h := Q.strict 0 (0-1) e (Q.separate 0)
  let d := turn2 (Q.p 0) (Q.p (0+1)) (Q.p (0-1))
  change 0 < sign Q.clockwise * d at h
  change |d| / d = sign Q.clockwise
  have a : d ≠ 0 := right_ne_zero_of_mul h.ne'
  apply (div_eq_iff a).mpr
  cases q : Q.clockwise
  · rw [q] at h
    simp only [sign,Bool.false_eq_true,ite_false,one_mul] at h ⊢
    exact abs_of_pos h
  rw [q] at h
  simp only [sign,ite_true,neg_one_mul,neg_pos] at h ⊢
  exact abs_of_neg h

theorem coords_read (p : Count s (fun x => n x + 1))
    (w : PointData (family s (fun x => Fin (n x+1))) (fun y => (P y.1).p y.2)) :
    Polygon.Read s P := by
  have q (j : ∀ x, Fin (n x+1)) (u : Count s (fun x => (j x).val)) :
      PointData s (fun x => (P x).p (j x)) :=
    ⟨w.fst.lift (fun x => ⟨x,j x⟩) ((Computes.source s).pair u),
      w.snd.lift (fun x => ⟨x,j x⟩) ((Computes.source s).pair u)⟩
  have z := Count.const s 0
  have a := q (fun _ => 0) z
  have b := q (fun _ => 0+1) (Count.nextIndex p (fun _ => 0) z)
  have c := q (fun _ => 0-1) (Count.prevIndex p (fun _ => 0) z)
  have h := ((b.fst.sub a.fst).mul (c.snd.sub a.snd)).sub
    ((b.snd.sub a.snd).mul (c.fst.sub a.fst))
  exact ⟨p,((read_abs h).div h).change (fun x => orientation (P x)),w⟩

#print axioms coords_read
end Polygon
end TriangleTree.Book.Jacket
