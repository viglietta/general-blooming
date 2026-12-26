import SolverSampleLayout

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open Clear.Order.Layout
open Balance.Zigzag
variable {n : ℕ} {d : SaddleKin.Side} {G : ℕ → ℕ → Prop}

def complete (G : ℕ → ℕ → Prop) (x : Span) := G x.a x.b ∧ G x.b x.c ∧ G x.c x.a

structure Test (d : SaddleKin.Side) (n : ℕ) (G : ℕ → ℕ → Prop) : Prop where
  one : ∀ i j, G i j ∨ G j i
  edge : ∀ i, i < 2*n+3 → G i (i+1)
  absent : ∀ t : Tile d n, ¬ complete G (indices t)

namespace Test
variable (a : Test d n G)
include a

theorem reduce (t : Tile d n) (l : G (indices t).a (indices t).b)
    (r : G (indices t).b (indices t).c) :
    G (indices t).a (indices t).c ∧ ¬ G (indices t).c (indices t).a := by
  have h : ¬ G (indices t).c (indices t).a := fun k => a.absent t ⟨l,r,k⟩
  exact ⟨(a.one _ _).resolve_right h,h⟩

theorem bar {i : ℕ} (h : i < n) : G (rep d n i) (rep d n (i+1)) := by
  have g : G (2*i+1) (rep d n (i+1)) := by
    by_cases k : i+1 < n
    · rw [rep,ite_eq_left k,show 2*(i+1) = (2*i+1)+1 by omega]
      exact a.edge _ (by omega)
    have b : i+1 = n := by omega
    rw [b,last]
    cases d
    · have v := a.edge (2*n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at v
      have f := (a.reduce (.lip rfl) v
        (a.edge (2*n) (by omega))).1
      rw [show 2*i+1 = 2*n-1 by omega]
      exact f
    rw [upper,show 2*n = 2*i+1+1 by omega]
    exact a.edge _ (by omega)
  rw [show rep d n i = 2*i by simp [rep,h]]
  exact (a.reduce (.bar ⟨i,h⟩) (a.edge _ (by simp [indices]; omega)) g).1

theorem zigzag {i : ℕ} (k : i < n) :
    G (rep d n ((i+1)/2)) (rep d n (n-i/2)) := by
  by_cases h : i < n-1
  · let j : Cut n := ⟨i,h⟩
    have w := zigzag (i:=i+1) (by omega)
    change G (rep d n (start j)) (rep d n (stop j))
    apply (a.reduce (.wing j) ?_ ?_).1
    · change G (rep d n (start j)) (rep d n (tip j))
      by_cases p : i % 2 = 0
      · rw [show tip j = start j+1 by simp [tip,j,p]]
        exact a.bar (by unfold start; dsimp [j]; omega)
      rw [show start j = (i+1+1)/2 by unfold start; dsimp [j]; omega,
        show tip j = n-(i+1)/2 by unfold tip stop; dsimp [j]; split <;> omega]
      exact w
    change G (rep d n (tip j)) (rep d n (stop j))
    by_cases p : i % 2 = 0
    · rw [show tip j = (i+1+1)/2 by unfold tip start; dsimp [j]; split <;> omega,
        show stop j = n-(i+1)/2 by unfold stop; dsimp [j]; omega]
      exact w
    rw [show tip j = stop j-1 by simp [tip,j,p]]
    have u := a.bar (i:=stop j-1) (by unfold stop; dsimp [j]; omega)
    rw [Nat.sub_add_cancel (by unfold stop; dsimp [j]; omega : 1 ≤ stop j)] at u
    exact u
  rw [show n-i/2 = (i+1)/2 + 1 by omega]
  exact a.bar (by omega)
termination_by n-i
decreasing_by omega

theorem caps (h : 0 < n) {i : ℕ} (l : upper d n ≤ i) (r : i ≤ 2*n+2) :
    G 0 (i+1) ∧ ¬ G (i+1) 0 := by
  have p : G 0 i := by
    rcases l.eq_or_lt with e|k
    · subst i
      have v := a.zigzag (i:=0) h
      simpa only [show (0+1)/2 = (0:ℕ) by decide,first d h,
        Nat.zero_div,Nat.sub_zero,last] using v
    have v := (caps h (i:=i-1) (by omega) (by omega)).1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at v
  exact a.reduce (.cap i l r) p (a.edge i (by omega))
termination_by i
decreasing_by omega
end Test

theorem support (d : SaddleKin.Side) (h : 0 < n)
    (one : ∀ i j, G i j ∨ G j i) (edge : ∀ i, i < 2*n+3 → G i (i+1))
    (last : G (2*n+3) 0) :
    ∃ t : Tile d n, complete G (indices t) := by
  by_contra! a
  have v : Test d n G := ⟨one,edge,a⟩
  exact (v.caps h (i:=2*n+2) ((limits d n).2.trans (by omega)) le_rfl).2 last

#print axioms support
end Fill
end TriangleTree.Book.Jacket
