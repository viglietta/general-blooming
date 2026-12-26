import SolverSpineBranch

noncomputable section
namespace TriangleTree.Book
open SaddleMount SaddleMount.AcyclicStress
variable {ι : Type}
variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

open FreeNet FreeNet.Distributed Machine
open FreeNet.Distributed.Twelve (padded selector marked init Bits Rows)

variable {U B : Type} [Finite B] [TopologicalSpace U] [PreconnectedSpace U]

variable {W : Type} [Finite W]

def screened (cost : B → U → ℝ) (q : W → U → ℝ) : B ⊕ W → U → ℝ
  | .inl i => cost i
  | .inr j => fun x => 10000 - q j x

theorem necessary_screened {n : ℕ} (I : SingleCut.Instance n) (D : Machine E L R J K)
    (F : U → ι → Face) (safe : ∀ x, Safe (F x))
    (p : U → Room (Bits I) (Rows I)) (hc : Continuous p)
    (cost : B → U → ℝ) (ce : ∀ j, Continuous (cost j))
    (α : U → J → ℝ) (β : U → K → ℝ) (z : U → ℝ)
    (ca : ∀ j, Continuous fun x => α x j) (cb : ∀ k, Continuous fun x => β x k)
    (c : U → ℝ) (branch : Branch F z c)
    (q : W → U → ℝ) (cq : ∀ j, Continuous (q j))
    (strict : ∀ x, ClosedBox (p x) → box (α x) (β x) (z x) →
      (∀ j, 0 ≤ q j x) → ∀ j, 0 < q j x)
    (checks : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x → (∀ j, 0 < q j x) →
      ∀ e, ∃ t : Trial (F x), D.Check (α x) (β x) (z x) t e)
    (tail : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x → (∀ j, 0 < q j x) →
      ∀ j, cost j x = 10000 → ∃ t : Trial (F x), TerminalTest t (cost j x))
    (logic : ∀ x, ClosedBox (p x) → within cost x → box (α x) (β x) (z x) → 0 < c x → (∀ j, 0 < q j x) →
      ¬ misses (padded I) (selector I) (marked I) (p x) → ∃ t : Trial (F x), LogicTest t)
    {s t : U} (hs : ClosedBox (p s)) (bs : within cost s) (qs : ∀ j, 0 ≤ q j s)
    (ws : box (α s) (β s) (z s)) (cs : 0 ≤ c s) (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ below cost t ∧ 0 < c t ∧ inside (α t) (β t) (z t))) :
    I.canReverse := by
  have cont : ∀ j, Continuous (screened cost q j) := by
    rintro (i|j)
    · exact ce i
    exact continuous_const.sub (cq j)
  have base : within (screened cost q) s := by
    rintro (i|j)
    · exact bs i
    exact sub_le_self _ (qs j)
  have old {x} (h : within (screened cost q) x) : within cost x :=
    fun i => h (.inl i)
  have pos {x} (a : ClosedBox (p x)) (h : within (screened cost q) x)
      (u : box (α x) (β x) (z x)) : ∀ j, 0 < q j x :=
    strict x a u (fun j => by linarith only [show 10000-q j x ≤ 10000 from h (.inr j)])
  refine necessary_signed I D F safe p hc (screened cost q) cont α β z ca cb c branch
    (fun x a h u v => checks x a (old h) u v (pos a h u)) ?_
    (fun x a h u v => logic x a (old h) u v (pos a h u))
    (s:=s) (t:=t) hs base ws cs ha ?_
  · rintro x a h u v (i|j) e
    · exact tail x a (old h) u v (pos a h u) i e
    have eq : 10000-q j x = 10000 := e
    exact False.elim ((sub_lt_self (10000:ℝ) (pos a h u j)).ne eq)
  exact fun h => ht ⟨h.1,fun j => h.2.1 (.inl j),h.2.2⟩

#print axioms necessary_screened
end TriangleTree.Book
