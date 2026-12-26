import SolverWingCriteria

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

variable {α : Type} {P : α → Face} {l k u v ε : ℝ}

def Witness (P : α → Face) (ε l k u v : ℝ) :=
  ∃ t : Trial P, ∀ x, t.F x = 0 → (∀ i, |x i| ≤ 1/12) →
    |t.first*(t.X x).a+u-l| ≤ 4*ε ∧ |t.second*(t.Y x).a+v-k| ≤ 4*ε

def exchange (t : Trial P) : Trial P where
  left := t.right
  right := t.left
  distinct := Ne.symm t.distinct
  F := t.F
  near := t.near
  X := t.Y
  Y := t.X
  solve x h := (t.solve x h).symm
  fit x h := (t.fit x h).symm
  first := t.second
  second := t.first
  pos := t.pos.symm

theorem Pair.witness {p : Pair} (a : p.Precise ε) {i j : α}
    (h : p.a = P i) (b : p.b = P j) (n : i ≠ j) :
    Witness P ε p.L.level p.R.level p.L.window.excess p.R.window.excess :=
  ⟨p.trial a.ready h b n,fun _ e _ => ⟨a.error _ a.tiltL e,a.error _ a.tiltR e⟩⟩

namespace Witness
variable (w : Witness P ε l k u v)
include w

theorem flip : Witness P ε k l v u := by
  obtain ⟨t,h⟩ := w
  exact ⟨exchange t,fun x a b => (h x a b).symm⟩

theorem logic (s : 4*ε ≤ 1/128) (a : 0 ≤ l) (b : 0 ≤ k)
    (d : u ≤ -1/64) (f : v ≤ -1/64) : ∃ t : Trial P, LogicTest t := by
  obtain ⟨t,h⟩ := w
  refine ⟨t,fun x e p => ?_⟩
  exact ⟨l,k,u,v,a,b,d,f,(h x e p).1.trans s,(h x e p).2.trans s⟩

theorem end_test {q a e f g : ℝ} (s : 4*ε ≤ 1)
    (hq : |q| ≤ 4) (ha : 1 ≤ a) (he : 0 ≤ e) (hg : 0 ≤ g)
    (L : l = gain q a e f - 5) (R : k = g+5) (m : u ≤ 3) (n : v ≤ 3) :
    ∃ t : Trial P, TerminalTest t f := by
  subst l k
  obtain ⟨t,h⟩ := w
  refine ⟨t,fun x y z => ?_⟩
  exact ⟨q,a,e,g,u,v,hq,ha,he,hg,m,n,(h x y z).1.trans s,(h x y z).2.trans s⟩

open Book
variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem guard (M : Machine E L R J K) (s : J → ℝ) (r : K → ℝ) (z : ℝ) (i : E)
    {a b : ℝ} (x : 0 ≤ a) (y : 0 ≤ b) (bound : 4*ε ≤ M.slack/8)
    (left : l = a - M.gap s r z i / 2) (right : k = b - M.gap s r z i / 2)
    (l₀ : u = M.slack/16) (r₀ : v = M.slack/16) :
    ∃ t : Trial P, M.Check s r z t i := by
  subst l k u v
  obtain ⟨t,h⟩ := w
  refine ⟨t,fun j d e => ?_⟩
  obtain ⟨c,f⟩ := h j d e
  have g (s u z : ℝ) : s+u-z = s-(z-u) := by ring
  rw [g] at c f
  exact ⟨a,b,x,y,c.trans bound,f.trans bound⟩

#print axioms flip
#print axioms guard
end Witness
end TriangleTree.Crossing
