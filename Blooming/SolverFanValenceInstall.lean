import SolverFanValencePanel

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

namespace Panel
variable {γ : Type}

def touch (P Q : Panel α γ) := ∀ x ∈ P.Zone ∩ Q.Zone, ∀ y ∈ P.Zone ∩ Q.Zone,
  x ≠ y → P.single x y ∧ Q.single x y

theorem touch.symm {P Q : Panel α γ} (h : P.touch Q) : Q.touch P :=
  fun x a y b z => (h x ⟨a.2,a.1⟩ y ⟨b.2,b.1⟩ z).symm

theorem install (P : ι → Panel α γ) (V : γ → Set α)
    (one : ∀ x, Two (fun i => x ∈ (P i).Zone))
    (adj : ∀ i j, i ≠ j → (P i).touch (P j))
    (read : ∀ x y t, hits V x y t → ∃ i, (P i).has x y t) : Clean V := by
  intro x y e i j k h g u
  obtain ⟨d,a⟩ := read _ _ _ h
  obtain ⟨f,b⟩ := read _ _ _ g
  obtain ⟨r,c⟩ := read _ _ _ u
  have l := inside_pair a
  have m := inside_pair b
  have n := inside_pair c
  have same {v w : ι} (h : v ≠ w) (p : x ∈ (P v).Zone ∧ y ∈ (P v).Zone)
      (q : x ∈ (P w).Zone ∧ y ∈ (P w).Zone) : (P v).single x y :=
    (adj v w h x ⟨p.1,q.1⟩ y ⟨p.2,q.2⟩ e).1
  by_cases z : d = f
  · subst f
    by_cases w : d = r
    · subst r
      exact (P d).two e i j k a b c
    exact .inl (same w l n _ _ a b)
  rcases (one x d f r l.1 m.1 n.1).resolve_left z with rfl|rfl
  · exact .inr (.inl (same z l m _ _ c a))
  exact .inr (.inr (same (Ne.symm z) m l _ _ c b))

theorem overlap {m : ℕ} {I J : Type}
    {D : Fill.Mesh ι n} {E : Fill.Mesh κ m}
    {f : Fin (n+1) → α} {g : Fin (m+1) → α}
    {u : I → Fin (n+1)} {v : J → Fin (m+1)}
    {a : Function.Injective f} {b : Function.Injective g}
    {p : Clean (polygon D)} {q : Clean (polygon E)}
    {l : Function.Injective u} {r : Function.Injective v}
    {s : ι ⊕ I → γ} {t : κ ⊕ J → γ}
    (i : Fin (n+1)) (j : Fin (m+1)) (z : i ∉ range u) (w : j ∉ range v)
    (h : ∀ x ∈ range f ∩ range g,
      x ∈ range (f ∘ endpoint i) ∧ x ∈ range (g ∘ endpoint j)) :
    (build a p l s).touch (build b q r t) := by
  intro x hx y hy e
  have X := h x hx
  have Y := h y hy
  exact ⟨hidden _ _ _ _ z e X.1 Y.1,hidden _ _ _ _ w e X.2 Y.2⟩

#print axioms install
end Panel
end TriangleTree.Growth.Valence
