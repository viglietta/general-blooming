import SolverFanWriteOffsets
import SolverBookRead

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

namespace Layout
theorem paint_value {A : Type} [Fintype A] {n : ℕ} (L : Layout A n)
    (shaft : Option A → ℝ) (loose : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    L.paint shaft loose i =
      if (L.atSide none).val = i.val then shaft none else
        loose i + ∑ j, if (L.atSide (some j)).val = i.val
          then shaft (some j) - loose i else 0 := by
  simp only [← Fin.ext_iff]
  by_cases h : L.atSide none = i
  · rw [ite_eq_left h,← h,paint_hinge]
  rw [ite_eq_right h]
  by_cases v : ∃ j, L.atSide (some j) = i
  · obtain ⟨j,rfl⟩ := v
    rw [paint_hinge,Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
      ring
    · intro k _ ne
      exact ite_eq_right (fun t => ne (Option.some.inj (L.inj t)))
    simp
  have e : L.free i := by
    rintro (_|j)
    · exact h
    exact fun z => v ⟨j,z⟩
  rw [paint_free _ _ _ e,Finset.sum_eq_zero,add_zero]
  exact fun j _ => ite_eq_right (e (some j))

variable {A : X → Type} [∀ x, Fintype (A x)] [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]
    {L : ∀ x, Layout (A x) (n x)} {shaft : ∀ x, Option (A x) → ℝ}
    {loose : ∀ x, Fin (n x+1) → ℝ}

theorem record (r : Listed s A)
    (z : Count s (fun x => ((L x).atSide none).val))
    (y : Count (family s A) (fun t => ((L t.1).atSide (some t.2)).val))
    (a : Scalar s (fun x => shaft x none))
    (b : Scalar (family s A) (fun t => shaft t.1 (some t.2)))
    (c : Scalar (family s (fun x => Fin (n x+1))) (fun t => loose t.1 t.2)) :
    Scalar (family s (fun x => Fin (n x+1)))
      (fun t => (L t.1).paint (shaft t.1) (loose t.1) t.2) := by
  let D := labels (fun x => Fin (n x+1))
  have u := Computes.outer s D
  have k : Count (Computes.extend s D) (fun t => t.2.val) := Computes.inner s D
  let E := fun t : Sigma (fun x => Fin (n x+1)) => A t.1
  let p := fun w : Sigma E => (⟨w.1.1,w.2⟩ : Sigma A)
  have e := (u.weaken (labels E)).pair (Computes.inner (Computes.extend s D) (labels E))
  have m := Scalar.branch (Count.eq (y.lift p e) (k.weaken (labels E)))
    ((b.lift p e).sub (c.lift Sigma.fst (Computes.outer _ (labels E)))) (Scalar.zero _)
  have g := Attach.total_cost (r.lift Sigma.fst u) (fun t j =>
    if ((L t.1).atSide (some j)).val = t.2.val
      then shaft t.1 (some j) - loose t.1 t.2 else 0) m
  exact (Scalar.branch (Count.eq (z.weaken D) k) (a.lift Sigma.fst u) (c.add g)).change
    fun t => (paint_value _ _ _ _).symm

#print axioms record
end Layout
end TriangleTree.Book.Jacket
