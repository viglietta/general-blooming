import SolverTriangularAxisTest
import SolverCompanionGuard

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity

def pad {n : ℕ} (c : Fin n → Polar.Table) (i : ℕ) : Polar.Table :=
  if h : i < n then c ⟨i,h⟩ else fun _ _ => 0

theorem pad_eq {n : ℕ} (c : Fin n → Polar.Table) (i : Fin n) : pad c i.val = c i := by
  rw [pad,dite_eq_left i.isLt]

variable {X : Type} {s : X → Word} {n i : X → ℕ} {c : ∀ x, Fin (n x) → Polar.Table}

theorem pad_space (hn : Short s n) (hc : Param.AxisAccess s c) (hi : Short s i) :
    Walk.Entries s (fun x => pad (c x) (i x)) := by
  intro Y v x a b hx ha hb
  let valid (y : Y) := i (x y) < n (x y)
  let idx (y : Subtype valid) : Fin (n (x y.val)) := ⟨i (x y.val),y.property⟩
  have read : Walk.Entries (fun y : Subtype valid => v y.val)
      (fun y => c (x y.val) (idx y)) :=
    hc (fun y : Subtype valid => x y.val) idx (hx.pull Subtype.val)
      ((hi.lift x hx).pull Subtype.val)
  have test := (hi.lift x hx).lt_bit (hn.lift x hx)
  have value := read id (Space.id _) (ha.pull Subtype.val) (hb.pull Subtype.val)
  apply (ExactInt.whenTrue (p:=fun y => i (x y) < n (x y)) test value).change
  intro y
  by_cases h : i (x y) < n (x y) <;> simp [pad,h,idx]

#print axioms pad_space
end Bridge.Workspace.Triangular.LocalAxis
