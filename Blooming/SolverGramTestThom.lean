import SolverGramTestHash
import SolverThomHash

namespace FiniteDrawing.FiniteZero.Thom
open Finset Complexity Bridge.Workspace
open Bridge.Emit (ones)
open scoped Classical

noncomputable def signatureInt (d : ℕ) (f : ℕ → ℝ) (a : ℝ) (j : Fin d) :=
  signed (jet d f (j.val+1) a)

variable {X : Type} {s : X → Word}

def RootMoments (s : X → Word) (d : X → ℕ) (f : X → ℕ → ℝ) (q : X → ℝ → ℤ)
    (r : X → Finset ℝ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {n : Y → ℕ} {t : Y → ℕ → ℕ},
    Space u (fun y => s (x y)) → Space u (fun y => ones (n y)) → Columns u t →
    ExactInt u (fun y => ∑ a ∈ r (x y), ∏ j ∈ range (n y),
      Features.atom (signatureInt (d (x y)) (f (x y)) a) (q (x y) a) (t y j))

namespace RootMoments
variable {d m i : X → ℕ} {f : X → ℕ → ℝ} {q : X → ℝ → ℤ} {r : X → Finset ℝ}

theorem lift (h : RootMoments s d f q r) {Y : Type} {u : Y → Word} (x : Y → X)
    (hx : Space u (fun y => s (x y))) :
    RootMoments u (d ∘ x) (f ∘ x) (q ∘ x) (r ∘ x) := by
  intro Z v y n t hy hn ht
  exact h (x ∘ y) (t:=t) (hx.lift y hy) hn ht

theorem moments (h : RootMoments s d f q r) :
    Features.Moments (α:=fun x => ↥(r x)) (d:=d) s
      (fun x a => signatureInt (d x) (f x) a.val) (fun x a => q x a.val) := by
  intro Y u x n t hx hn ht
  apply (h x (t:=t) hx hn ht).change
  intro y
  exact (sum_coe_sort (r (x y)) (fun a => ∏ j ∈ range (n y),
    Features.atom (signatureInt (d (x y)) (f (x y)) a) (q (x y) a) (t y j))).symm

variable (h : RootMoments s d f q r) (hd : Short s d)
    (nz : ∀ x, ∃ j ≤ d x, f x j ≠ 0) (roots : ∀ x a, a ∈ r x ↔ value (d x) (f x) a = 0)
    (hm : Short s m) (pos : ∀ x, 0 < m x) (hi : Short s i)

include nz roots in
private theorem inj (x : X) :
    Function.Injective (fun a : ↥(r x) => signatureInt (d x) (f x) a.val) := by
  intro a b e
  apply Subtype.ext
  apply signature_injective (nz x) ((roots x _).mp a.property) ((roots x _).mp b.property)
  exact funext fun j => (signed_eq_iff _ _).mp (congrFun e j)

include nz roots in
private theorem card (x : X) : Fintype.card ↥(r x) ≤ d x := by
  have eq : (↑(r x) : Set ℝ) = {a | value (d x) (f x) a = 0} := Set.ext (roots x)
  rw [Fintype.card_coe,← Set.ncard_coe_finset,eq]
  exact (root_count (nz x)).2

include h hd nz roots hm pos hi

theorem occupied_space :
    Space s (fun x => [decide (occupied (d x) (f x) (m x) (i x))]) := by
  obtain ⟨k,hk,lt⟩ := hd.indexWidth
  apply (Features.hash_space (α:=fun x => ↥(r x)) (d:=d)
    (fun x a => signatureInt (d x) (f x) a.val) (fun x a => q x a.val) hd hk
    (fun _ _ _ => ternary _) (inj nz roots) (fun x => (card nz roots x).trans (lt x).le)
    h.moments hm pos hi).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  have eq (a : ℝ) : Features.labelVal (m x) (signatureInt (d x) (f x) a) =
      (label (d x) (f x) (m x) a : ℤ) := (label_int _ _ _ _).symm
  simp only [eq,Int.ofNat_inj,Subtype.exists,exists_prop,roots,occupied]

theorem query_space {b : X → ℤ} (hb : ExactInt s b) :
    Space s (fun x => [decide (∃ a, value (d x) (f x) a = 0 ∧
      label (d x) (f x) (m x) a = i x ∧ q x a = b x)]) := by
  obtain ⟨k,hk,lt⟩ := hd.indexWidth
  apply (Features.query_space (α:=fun x => ↥(r x)) (d:=d)
    (fun x a => signatureInt (d x) (f x) a.val) (fun x a => q x a.val) hd hk
    (fun _ _ _ => ternary _) (inj nz roots) (fun x => (card nz roots x).trans (lt x).le)
    h.moments hm pos hi hb).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  have eq (a : ℝ) : Features.labelVal (m x) (signatureInt (d x) (f x) a) =
      (label (d x) (f x) (m x) a : ℤ) := (label_int _ _ _ _).symm
  simp only [eq,Int.ofNat_inj,Subtype.exists,exists_prop,roots]

#print axioms occupied_space
#print axioms query_space
end RootMoments
end FiniteDrawing.FiniteZero.Thom
