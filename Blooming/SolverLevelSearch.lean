import SolverLevelCompare

namespace Bridge.Workspace
open Complexity FiniteDrawing.FiniteZero Thom
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {p : X → Poly} {d : X → ℕ} {f : X → ℝ → Prop}

structure RootList (s : X → Word) (p : X → Poly) (d : X → ℕ) : Prop where
  coeff : PolyAccess s p
  degree : Short s d
  nz : ∀ x, p x ≠ 0
  bound : ∀ x, natDegree (p x) ≤ d x

def RootTest (s : X → Word) (p : X → Poly) (f : X → ℝ → Prop) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {a : Y → ℝ},
    Space u (fun y => s (x y)) → LevelCode u a → (∀ y, (p (x y)).eval (a y) = 0) →
    Space u (fun y => [decide (f (x y) (a y))])

namespace RootList
variable (h : RootList s p d)

theorem lift {Y : Type} {u : Y → Word} (h : RootList s p d) (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : RootList u (p ∘ x) (d ∘ x) :=
  ⟨h.coeff.lift x ctx,h.degree.lift x ctx,fun y => h.nz (x y),fun y => h.bound (x y)⟩

def ok (d : ℕ) (p : Poly) (f : ℝ → Prop) (i : ℕ) :=
  occupied d p.coeff (Thom.modulus d p.coeff) i ∧ f (rootAt d p.coeff i)

theorem valid_iff (h : RootList s p d) (x : X) (F : ℝ → Prop) :
    (∃ i < SignHash.width (d x), ok (d x) (p x) F i) ↔ ∃ y, (p x).eval y = 0 ∧ F y := by
  constructor
  · rintro ⟨i,_,r,t⟩
    exact ⟨_,(eval_value (h.bound x) _).trans (rootAt_spec r).1,t⟩
  · rintro ⟨a,ha,t⟩
    rw [eval_value (h.bound x)] at ha
    refine ⟨_,root_label_lt (d x) (p x).coeff a,⟨a,ha,rfl⟩,?_⟩
    rwa [rootAt_eq (coeff_ne (h.nz x) (h.bound x)) ha rfl]

theorem check {j : X → ℕ} (h : RootList s p d) (test : RootTest s p f) (hj : Short s j) :
    Space s (fun x => [decide (ok (d x) (p x) (f x) (j x))]) := by
  let V x := occupied (d x) (p x).coeff (Thom.modulus (d x) (p x).coeff) (j x)
  let x := @Subtype.val X V
  have ctx := (Space.id s).pull x
  let A := LevelCode.ofIndex (h.coeff.lift x ctx) (h.degree.pull x) (hj.pull x)
    (fun y => h.nz (x y)) (fun y => h.bound (x y)) (fun y => y.property)
  have answer := test x ctx A A.zero
  apply (Space.whenTrue (p:=V) (h.coeff.root_occupied h.degree h.bound h.nz hj) answer).change
  intro z
  by_cases valid : V z
  · rw [dite_eq_left valid]
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact (and_iff_right valid).symm
  · rw [dite_eq_right valid]
    unfold V at valid
    simp [ok,valid]

theorem search (h : RootList s p d) (test : RootTest s p f) :
    Space s (fun x => [decide (∃ y, (p x).eval y = 0 ∧ f x y)]) := by
  have scan : Space s (fun x => [decide (∃ j < SignHash.width (d x), ok (d x) (p x) (f x) j)]) := by
    apply (width_space h.degree).exists_lt (fun x j => ok (d x) (p x) (f x) j)
    intro Y u x j ctx hj
    exact (h.lift x ctx).check (f:=f ∘ x)
      (by intro Z v y a sub; exact test (x ∘ y) (ctx.lift y sub)) hj
  apply scan.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,h.valid_iff]

theorem pick (h : RootList s p d) (test : RootTest s p f)
    (exist : ∀ x, ∃ y, (p x).eval y = 0 ∧ f x y) :
    ∃ a : X → ℝ, Nonempty (LevelCode s a) ∧ ∀ x, (p x).eval (a x) = 0 ∧ f x (a x) := by
  let score (x : X) (i : ℕ) : ℤ := if ok (d x) (p x) (f x) i then 1 else 0
  have fast : IntFamily s score := by
    intro Y u x j ctx hj
    have bit := (h.lift x ctx).check (f:=f ∘ x)
      (by intro Z v y a sub; exact test (x ∘ y) (ctx.lift y sub)) hj
    apply (ExactInt.cond bit (ExactInt.const u 1) (ExactInt.const u 0)).change
    intro y
    simp [score]
  let j x := lastNZ (score x) (SignHash.width (d x))
  have hj : Short s j := IntFamily.last fast (width_space h.degree)
  have hit (x) : ok (d x) (p x) (f x) (j x) := by
    obtain ⟨k,lk,yes⟩ := (h.valid_iff x _).mpr (exist x)
    have a : score x k ≠ 0 := by simp [score,yes]
    by_contra bad
    exact lastNZ_exists _ _ ⟨k,lk.le,a⟩ (ite_eq_right bad)
  let A := LevelCode.ofIndex h.coeff h.degree hj h.nz h.bound (fun x => (hit x).1)
  exact ⟨_,⟨A⟩,fun x => ⟨A.zero x,(hit x).2⟩⟩

#print axioms search
#print axioms pick
end RootList
end
end Bridge.Workspace
