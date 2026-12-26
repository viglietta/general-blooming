import SolverContactRadiusLabels
import SolverWalkProduct

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n d : X → ℕ} {p : X → Poly}

structure CoordinateCodes (s : X → Word) (n : X → ℕ) (p : X → Poly) (d : X → ℕ) where
  roots : RootList s p d
  bits : X → ℕ
  width : Space s (fun x => ones (bits x))
  fits : ∀ x, Param.tagBound (n x) (d x) ≤ 2^(bits x)

namespace CoordinateCodes
theorem ofList (h : RootList s p d) (hn : Space s (fun x => ones (n x))) :
    Nonempty (CoordinateCodes s n p d) := by
  obtain ⟨w,hw,b⟩ := (Param.tagBound_space hn h.degree).indexWidth
  exact ⟨⟨h,w,hw,fun x => (b x).le⟩⟩

variable (C : CoordinateCodes s n p d)
def code (x : X) {l : ℕ} (z : Fin l → ℝ) :=
  counter (C.bits x) (VectorRead.token (d x) (p x) z)

@[simp] theorem length (x : X) {l : ℕ} (z : Fin l → ℝ) :
    (C.code x z).length = C.bits x := counter_length _ _

theorem value (x : X) {l : ℕ} (z : Fin l → ℝ) (le : l ≤ n x) :
    Controller.value (C.code x z) = VectorRead.token (d x) (p x) z := by
  apply counter_value
  exact (VectorRead.size (d x) (p x) z).trans_le
    ((Nat.pow_le_pow_right (Param.width_pos (d x)) le).trans (C.fits x))

variable {Y : Type} {u : Y → Word} {l : Y → ℕ} {z : ∀ y, Fin (l y) → ℝ}

theorem write (x : Y → X) (ctx : Space u (fun y => s (x y)))
    (hl : Space u (fun y => ones (l y))) (root : ∀ y i, (p (x y)).eval (z y i) = 0)
    (hz : VectorRead u z) : Space u (fun y => C.code (x y) (z y)) :=
  (VectorRead.encode (z:=z) hl (C.roots.lift x ctx) root hz).field (C.width.lift x ctx)

theorem read (x : Y → X) (ctx : Space u (fun y => s (x y)))
    (le : ∀ y, l y ≤ n (x y)) (root : ∀ y i, (p (x y)).eval (z y i) = 0)
    (hz : Space u (fun y => C.code (x y) (z y))) : VectorRead u z := by
  have fast := (Short.ofWord hz).change (fun y => C.value (x y) (z y) (le y))
  intro Z t y i e hi
  exact VectorRead.decode (z:=z) (C.roots.lift x ctx) root fast y i e hi

#print axioms ofList
#print axioms write
#print axioms read
end CoordinateCodes
end
end Bridge.Workspace
