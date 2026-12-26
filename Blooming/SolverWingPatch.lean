import SolverWingParcel

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {n : ℕ}

def choose (r : ℕ) (a : Fin r → Fin r → Prop) : Equiv.Perm (Fin r) :=
  if h : ∃ e : Equiv.Perm (Fin r), ∀ i, ¬a i (e i) then h.choose else Equiv.refl _

structure Sparse (a : Fin n → Fin n → Prop) : Prop where
  rows : ∀ i, (univ.filter (a i)).card ≤ 15
  cols : ∀ j, (univ.filter fun i => a i j).card ≤ 10

theorem choose_ok {r : ℕ} (a : Fin r → Fin r → Prop) (size : 26 ≤ r) (h : Sparse a) :
    ∀ i, ¬a i (choose r a i) := by
  obtain ⟨e,safe⟩ := avoid (Equiv.refl (Fin r)) (by rw [Fintype.card_fin]; omega)
    (fun i => univ.filter (a i)) (fun j => univ.filter fun i => a i j)
    (fun i j p => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp p).2⟩)
    h.rows h.cols
  have good : ∃ e : Equiv.Perm (Fin r), ∀ i, ¬a i (e i) :=
    ⟨e,fun i p => safe i (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
  rw [choose,dite_eq_left good]
  exact good.choose_spec

variable (room : 26 ≤ n) (a : Fin n → Fin n → Prop)

def square (i : Fin n) (u v : Fin (length i)) :=
  a (place room i u) (place room i v)

theorem small (h : Sparse a) (i : Fin n) : Sparse (square room a i) where
  rows u := (restrict_card (place room i) (a (place room i u))).trans (h.rows _)
  cols v := (restrict_card (place room i) (fun j => a j (place room i v))).trans (h.cols _)

def send (i : Fin n) :=
  place room i (choose (length i) (square room a i) (localIndex room i))

theorem legal (h : Sparse a) (i : Fin n) : ¬ a i (send room a i) := by
  have u := choose_ok _ (spec room i).1 (small room a h i) (localIndex room i)
  unfold square at u
  rw [rebuild] at u
  exact u

#print axioms legal
end
end TriangleTree.Comparisons.Local
