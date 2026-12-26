import SolverContactRadiusFiber

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep
open SectionTerms (onVector locus)
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n k : X → ℕ} {P h Q : X → Term}

private theorem bits {P Q : Prop} {a : Decidable P} {b : Decidable Q} (h : P ↔ Q) :
    @decide P a = @decide Q b := by
  cases propext h
  rw [Subsingleton.elim a b]

theorem hits_list {p : X → Poly} {d : X → ℕ} {a : X → ℝ}
    (u : RootList s p d) (A : LevelCode s a) :
    Space s (fun x => [decide ((p x).eval (a x) = 0)]) := by
  have test : RootTest s p (fun x t => t = a x) := by
    intro Y t x b ctx B _
    apply (B.eq (A.lift x ctx)).change
    intro y
    simp only [List.cons.injEq,and_true]
    apply bits
    exact Iff.rfl
  apply (u.search (f:=fun x t => t = a x) test).change
  intro x
  simp only [List.cons.injEq,and_true]
  apply bits
  simp

def LayerLists (s : X → Word) (p : ∀ x, Fin (k x) → Poly) :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X) (i : ∀ y, Fin (k (x y))),
    Space t (fun y => s (x y)) → Short t (fun y => (i y).val) →
      ∃ D, RootList t (fun y => p (x y) (i y)) D

theorem LayerLists.uniform {p : X → Poly} {d : X → ℕ} (k : X → ℕ)
    (u : RootList s p d) : LayerLists s (fun x (_ : Fin (k x)) => p x) :=
  fun x _ ctx _ => ⟨_,u.lift x ctx⟩

def restrictFirst {n k : ℕ} (le : k ≤ n) (p : Fin k → Poly)
    (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {z | z ∈ S ∧ ∀ i : Fin k, (p i).eval (z (Fin.castLE le i)) = 0}

theorem FiberTest.layers {p : ∀ x, Fin (k x) → Poly}
    (test : FiberTest s n P h)
    (hk : Space s (fun x => ones (k x))) (le : ∀ x, k x ≤ n x)
    (ls : LayerLists s p)
    (eq : ∀ x, locus (n x) (Q x) = restrictFirst (le x) (p x) (locus (n x) (P x))) :
    FiberTest s n Q h := by
  intro Y t x z a ctx read A
  have old := test x z ctx read A
  let ok (y : Y) (i : Fin (k (x y))) :=
    (p (x y) i).eval (z y (Fin.castLE (le (x y)) i)) = 0
  have all := Short.all_Fin (Short.ofUnary (hk.lift x ctx)) ok (by
    intro Z b y i link hi
    obtain ⟨D,u⟩ := ls (x ∘ y) i (ctx.lift y link) hi
    obtain ⟨B⟩ := read y (fun v => Fin.castLE (le (x (y v))) (i v)) link hi
    apply (hits_list u B).change
    intro v
    simp only [List.cons.injEq,and_true]
    apply bits
    exact Iff.rfl)
  apply (old.andDecide all).change
  intro y
  simp only [List.cons.injEq,and_true]
  apply bits
  rw [eq]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

#print axioms FiberTest.layers
end
end Bridge.Workspace.Param
