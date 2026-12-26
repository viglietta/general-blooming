import SolverNestedSolve

namespace Bridge.Workspace.Descent
open Complexity SourceSpace SingleCut
open Emit (ones)
noncomputable section

structure Family (A X : Type) where
  code : A → Word
  input : A → X
  rank : A → ℕ
  value : A → Bool

namespace Family
variable {A X : Type} (F : Family A X)

abbrev Live := {a // 0 < F.rank a}

structure Step (a : F.Live) where
  width : ℕ
  src : Bits width
  dst : Bits width
  child : Bits width → Bits width → A
  keep : ∀ i j, F.input (child i j) = F.input a.val
  down : ∀ i j, F.rank (child i j) < F.rank a.val
  rule : F.value a.val = true ↔
    Reach (fun i j => F.value (child i j) = true) src dst

def liveCode (a : F.Live) := F.code a.val

structure Fast (g : ∀ a, F.Step a) : Prop where
  live : Space F.code (fun a => [decide (0 < F.rank a)])
  bit : Space F.code (fun a => [if F.rank a = 0 then F.value a else false])
  width : Space F.liveCode (fun a => ones (g a).width)
  src : Space F.liveCode (fun a => (g a).src.val)
  dst : Space F.liveCode (fun a => (g a).dst.val)
  child : ∀ {Y : Type} {u : Y → Word} (a : Y → F.Live)
      (i j : ∀ y, Bits (g (a y)).width),
    Space u (fun y => F.liveCode (a y)) → Space u (fun y => (i y).val) →
    Space u (fun y => (j y).val) → Space u (fun y => F.code ((g (a y)).child (i y) (j y)))

variable {F}
variable (g : ∀ a, F.Step a)

structure Row (A : Type) where
  width : ℕ
  src : Bits width
  dst : Bits width
  call : Bits width → Bits width → A

def row (a : A) : Row A :=
  if h : 0 < F.rank a then
    let r := g ⟨a,h⟩
    ⟨r.width,r.src,r.dst,r.child⟩
  else ⟨0,decode 0 0,decode 0 0,fun _ _ => a⟩

theorem smaller (a : A) (i j : Bits (row g a).width) (h : 0 < F.rank a) :
    F.rank ((row g a).call i j) < F.rank a := by
  generalize hi : row g a = r at *
  rw [row,dite_eq_left h] at hi
  subst r
  exact (g ⟨a,h⟩).down i j

theorem keep (a : A) (i j : Bits (row g a).width) (h : 0 < F.rank a) :
    F.input ((row g a).call i j) = F.input a := by
  generalize hi : row g a = r at *
  rw [row,dite_eq_left h] at hi
  subst r
  exact (g ⟨a,h⟩).keep i j

theorem rule (a : A) (h : 0 < F.rank a) :
    F.value a = true ↔ Reach (fun i j => F.value ((row g a).call i j) = true)
      (row g a).src (row g a).dst := by
  rw [row,dite_eq_left h]
  exact (g ⟨a,h⟩).rule

#print axioms rule
end Family
end
end Bridge.Workspace.Descent
