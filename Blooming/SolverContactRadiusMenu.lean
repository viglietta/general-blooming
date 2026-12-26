import SolverContactRadiusEndpoints
import SolverTriangularSolve
import SolverTriangularScale

namespace Bridge.Workspace.Triangular.Menu
open Complexity Rewrite Finset FiniteDrawing.FiniteZero Thom
open Emit (ones)
noncomputable section

theorem value_degree {k : ℕ} (i : Fin k) (D : ℕ) (c : ℕ → ℝ) :
    Degree D (fun z : Fin k → ℝ => Thom.value D c (z i)) := by
  have base : Degree 1 (fun z : Fin k → ℝ => z i) := .coord _
  have all : ∀ r ≤ D+1, Degree D (fun z : Fin k → ℝ => ∑ j ∈ range r, c j * z i ^ j) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [range_zero,sum_empty]
      exact (Degree.const _).raise (Nat.zero_le _)
    | succ r ih =>
      intro hr
      simp only [sum_range_succ]
      exact (ih (by omega)).add (((Degree.const (c r)).mul (pow_deg base r)).raise (by omega))
  exact all _ le_rfl

def fixed (i d : ℕ) (c : ℕ → ℤ) : Menu i where
  count := 1
  deg := d
  eqn _ _ := Thom.value d (fun j => (c j : ℝ))
  grid _ H t := ∑ j ∈ range (d+1), c j * (digits H t i : ℤ)^j
  degree _ _ hi := value_degree ⟨i,hi⟩ _ _
  sample _ _ _ := by simp only [Thom.value,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

variable {X : Type} {s : X → Word} {i d k : X → ℕ} {c : X → ℕ → ℤ}
    {p : X → Poly} {z w : ∀ x, Fin (k x) → ℝ}

theorem fixed_read (hi : Short s i) (hd : Short s d) (hc : IntFamily s c) :
    Read s (fun x => fixed (i x) (d x) (c x)) := by
  refine ⟨Short.const _ _,hd,?_⟩
  intro Y t x j H g ctx _ hH hg
  have base := (digits_space hH hg (hi.lift x ctx)).exactInt
  have terms : IntFamily t (fun y l => c (x y) l * (digits (H y) (g y) (i (x y)) : ℤ)^l) := by
    intro Z u y l sub hl
    exact (hc (x ∘ y) (ctx.lift y sub) hl).mul ((base.lift y sub).pow hl)
  exact terms.sum (hd.succ.lift x ctx)

theorem fixed_root {i d : ℕ} {p : Poly} {c : ℕ → ℤ}
    (nz : p ≠ 0) (dp : natDegree p ≤ d) (eq : ∀ j, (c j : ℝ) = p.coeff j)
    (a : Fin i → ℝ) (v : ℝ) :
    (fixed i d c).Root a v ↔ p.eval v = 0 := by
  have live : ∃ t, p.eval t ≠ 0 := by
    by_contra no
    exact Set.infinite_univ (α:=ℝ) ((finite_roots nz).1.subset
      (fun t _ => Classical.byContradiction fun e => no ⟨t,e⟩))
  have ev (j t) : (fixed i d c).eqn j a t = p.eval t := by
    simp only [fixed,eq,eval_value dp]
  constructor
  · rintro ⟨j,_,_,h⟩
    rwa [ev] at h
  · intro h
    obtain ⟨t,ht⟩ := live
    exact ⟨0,Nat.zero_lt_one,⟨t,by rwa [ev]⟩,by rwa [ev]⟩

theorem fixed_book (k : X → ℕ) (h : RootList s p d) :
    ∃ m : ∀ x, Book (k x), Pages s m ∧
      ∀ x i a v, (m x i).Root a v ↔ (p x).eval v = 0 := by
  obtain ⟨c,hc,eq⟩ := h.coeff
  have both : Space (Polar.request s k) (fun a => pairWords (s a.1) (ones a.2.val)) := Space.id _
  have fam : IntFamily (Polar.request s k) (fun a => c a.1) := by
    intro Y t x j ctx hj
    exact hc (Sigma.fst ∘ x) (both.fstField.lift x ctx) hj
  refine ⟨fun x i => fixed i.val (d x) (c x),?_,fun x _ =>
    fixed_root (h.nz x) (h.bound x) (eq x)⟩
  exact fixed_read (Short.ofUnary both.sndField) (h.degree.lift Sigma.fst both.fstField) fam

theorem endpoints (hk : Space s (fun x => ones (k x))) (l : VectorRead s z) (r : VectorRead s w) :
    ∃ m : ∀ x, Book (k x), Pages s m ∧
      ∀ x i a j, (m x i).Root a (z x j) ∧ (m x i).Root a (w x j) := by
  obtain ⟨p,d,hp,ok⟩ := l.pair_carrier r hk
  obtain ⟨m,hm,h⟩ := fixed_book k hp
  refine ⟨m,hm,fun x i a j => ?_⟩
  rw [h,h]
  exact ok x j

#print axioms fixed_book
#print axioms endpoints
end
end Bridge.Workspace.Triangular.Menu
