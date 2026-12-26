import SolverThomModulus

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace
open scoped Classical
noncomputable section

def rootAt (d : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h : occupied d f (modulus d f) i then Classical.choose h else 0

def readLabel (d : ℕ) (f : ℕ → ℝ) (i : ℕ) (q : ℝ → ℤ) : ℤ :=
  if occupied d f (modulus d f) i then q (rootAt d f i) else 0

section
variable {d i : ℕ} {f : ℕ → ℝ} {a : ℝ}

theorem rootAt_spec (h : occupied d f (modulus d f) i) :
    value d f (rootAt d f i) = 0 ∧ label d f (modulus d f) (rootAt d f i) = i := by
  rw [rootAt,dite_eq_left h]
  exact Classical.choose_spec h

theorem rootAt_eq (nz : ∃ j ≤ d, f j ≠ 0) (ha : value d f a = 0)
    (e : label d f (modulus d f) a = i) : rootAt d f i = a := by
  obtain ⟨hr,eq⟩ := rootAt_spec (d:=d) (f:=f) (i:=i) ⟨a,ha,e⟩
  exact modulus_good nz hr ha (eq.trans e.symm)

theorem readLabel_empty (h : ¬occupied d f (modulus d f) i) (q : ℝ → ℤ) :
    readLabel d f i q = 0 := ite_eq_right h

theorem readLabel_eq (nz : ∃ j ≤ d, f j ≠ 0) (ha : value d f a = 0)
    (e : label d f (modulus d f) a = i) (q : ℝ → ℤ) : readLabel d f i q = q a := by
  rw [readLabel,ite_eq_left (show occupied d f (modulus d f) i from ⟨a,ha,e⟩),rootAt_eq nz ha e]

theorem root_label_lt (d : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    label d f (modulus d f) a < SignHash.width d :=
  label_lt (modulus_pos d f) (modulus_le d f) f a

theorem readLabel_formula (nz : ∃ j ≤ d, f j ≠ 0) (i : ℕ) (q : ℝ → ℤ)
    (tern : ∀ a, value d f a = 0 → q a = -1 ∨ q a = 0 ∨ q a = 1) :
    readLabel d f i q =
      if ∃ a, value d f a = 0 ∧ label d f (modulus d f) a = i ∧ q a = 1 then 1
      else if ∃ a, value d f a = 0 ∧ label d f (modulus d f) a = i ∧ q a = -1 then -1
      else 0 := by
  by_cases h : occupied d f (modulus d f) i
  · obtain ⟨a,ha,e⟩ := h
    rw [readLabel_eq nz ha e,(modulus_good nz).test_iff ha e (fun a => q a = 1),
      (modulus_good nz).test_iff ha e (fun a => q a = -1)]
    rcases tern a ha with t|t|t <;> simp [t]
  · have no (b : ℤ) : ¬∃ a, value d f a = 0 ∧ label d f (modulus d f) a = i ∧ q a = b :=
      fun ⟨a,ha,e,_⟩ => h ⟨a,ha,e⟩
    rw [readLabel_empty h,ite_eq_right (no 1),ite_eq_right (no (-1))]

end

namespace RootMoments
variable {X : Type} {s : X → Word} {d i : X → ℕ} {f : X → ℕ → ℝ}
    {q : X → ℝ → ℤ} {r : X → Finset ℝ}
    (h : RootMoments s d f q r) (hd : Short s d)
    (nz : ∀ x, ∃ j ≤ d x, f x j ≠ 0) (roots : ∀ x a, a ∈ r x ↔ value (d x) (f x) a = 0)
    (hi : Short s i)
include h hd nz roots hi

theorem canonical_query {b : X → ℤ} (hb : ExactInt s b) :
    Space s (fun x => [decide (∃ a, value (d x) (f x) a = 0 ∧
      label (d x) (f x) (modulus (d x) (f x)) a = i x ∧ q x a = b x)]) :=
  h.query_space hd nz roots (h.modulus_space hd nz roots) (fun _ => modulus_pos _ _) hi hb

theorem read_space (tern : ∀ x a, value (d x) (f x) a = 0 →
    q x a = -1 ∨ q x a = 0 ∨ q x a = 1) :
    ExactInt s (fun x => readLabel (d x) (f x) (i x) (q x)) := by
  have plus := h.canonical_query hd nz roots hi (ExactInt.const s 1)
  have minus := h.canonical_query hd nz roots hi (ExactInt.const s (-1))
  apply (ExactInt.cond plus (ExactInt.const s 1)
    (ExactInt.cond minus (ExactInt.const s (-1)) (ExactInt.const s 0))).change
  intro x
  rw [readLabel_formula (nz x) (i x) (q x) (tern x)]
  simp only [decide_eq_true_eq]

end RootMoments
end

#print axioms rootAt_eq
#print axioms readLabel_eq
#print axioms RootMoments.read_space
end FiniteDrawing.FiniteZero.Thom
