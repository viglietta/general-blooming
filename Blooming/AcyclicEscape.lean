import AcyclicWall
import DividerEscape

noncomputable section
namespace TriangleTree
open SaddleMount SaddleMount.DividerSolve FreeNet FreeNet.Distributed
open FreeNet.Distributed.Twelve (padded selector marked init Bits Rows)

structure Face where
  apex : SaddleShell.Point
  lo : SaddleShell.Point
  hi : SaddleShell.Point

structure Weights where
  a : ℝ
  b : ℝ

def Face.atPoint (p : Face) (w : Weights) :=
  w.a • p.apex + w.b • p.lo + (1-w.a-w.b) • p.hi

def Weights.middle (w : Weights) := 0 < w.b ∧ w.a + w.b < 1

variable {α : Type}
def Safe (P : α → Face) := ∀ i j, i ≠ j → ∀ x y : Weights,
  x.middle → 0 < x.a → y.middle → 0 < y.a → (P i).atPoint x ≠ (P j).atPoint y

structure Trial (P : α → Face) where
  left : α
  right : α
  distinct : left ≠ right
  F : Vec →ᵃ[ℝ] Vec
  near : Near F (1/20)
  X : Vec → Weights
  Y : Vec → Weights
  solve : ∀ z, F z = 0 → (P left).atPoint (X z) = (P right).atPoint (Y z)
  fit : ∀ z, (∀ i, |z i| ≤ 1/12) → (X z).middle ∧ (Y z).middle
  first : ℝ
  second : ℝ
  pos : 0 < first ∧ 0 < second

variable {P : α → Face}

def Trial.success (t : Trial P) :=
  ∀ z, t.F z = 0 → (∀ i, |z i| ≤ 1/12) →
    0 < t.first * (t.X z).a ∧ 0 < t.second * (t.Y z).a

theorem Trial.collision (t : Trial P) (h : t.success) : ¬ Safe P := by
  obtain ⟨z,hz,_,b⟩ := t.near.interior_zero le_rfl
  have fit := t.fit z (fun i => (b i).2.1)
  obtain ⟨l,r⟩ := h z hz (fun i => (b i).2.1)
  intro no
  exact no _ _ t.distinct _ _ fit.1 (pos_of_mul_pos_right l t.pos.1.le)
    fit.2 (pos_of_mul_pos_right r t.pos.2.le) (t.solve z hz)

def LogicTest (t : Trial P) :=
  ∀ z, t.F z = 0 → (∀ i, |z i| ≤ 1/12) → ∃ F G l k : ℝ,
    0 ≤ F ∧ 0 ≤ G ∧ l ≤ -1/64 ∧ k ≤ -1/64 ∧
    |t.first * (t.X z).a + l - F| ≤ 1/128 ∧ |t.second * (t.Y z).a + k - G| ≤ 1/128

def TerminalTest (t : Trial P) (energy : ℝ) :=
  ∀ z, t.F z = 0 → (∀ i, |z i| ≤ 1/12) → ∃ q u e g l k : ℝ,
    |q| ≤ 4 ∧ 1 ≤ u ∧ 0 ≤ e ∧ 0 ≤ g ∧ l ≤ 3 ∧ k ≤ 3 ∧
    |t.first * (t.X z).a + l - (gain q u e energy - 5)| ≤ 1 ∧
    |t.second * (t.Y z).a + k - (g+5)| ≤ 1

theorem logic_hit (t : Trial P) (h : LogicTest t) : ¬ Safe P := by
  apply t.collision
  intro z hz b
  obtain ⟨_,_,_,_,f,g,c,d,a,e⟩ := h z hz b
  obtain ⟨x,y⟩ := ordinary f g a e c d
  constructor <;> linarith only [x,y]

theorem fan_hit (t : Trial P) (h : TerminalTest t 10000) : ¬ Safe P := by
  apply t.collision
  intro z hz b
  obtain ⟨_,_,_,_,_,_,q,u,e,g,l,k,a,b⟩ := h z hz b
  obtain ⟨x,y⟩ := terminal q u e g l k a b
  constructor <;> linarith only [x,y]

variable {U J : Type} [Finite J] [TopologicalSpace U] [PreconnectedSpace U]

def within (E : J → U → ℝ) (x : U) := ∀ j, E j x ≤ 10000
def below (E : J → U → ℝ) (x : U) := ∀ j, E j x < 10000

theorem necessary {n : ℕ} (I : SingleCut.Instance n)
    (F : U → α → Face) (safe : ∀ x, Safe (F x))
    (p : U → Room (Bits I) (Rows I)) (hc : Continuous p)
    (E : J → U → ℝ) (ce : ∀ j, Continuous (E j))
    (tail : ∀ x, ClosedBox (p x) → within E x → ∀ j, E j x = 10000 →
      ∃ t : Trial (F x), TerminalTest t (E j x))
    (logic : ∀ x, ClosedBox (p x) → within E x →
      ¬ misses (padded I) (selector I) (marked I) (p x) → ∃ t : Trial (F x), LogicTest t)
    {s t : U} (hs : ClosedBox (p s)) (bs : within E s)
    (ha : Completes (bits (p s)) (init I)) (ht : ¬ (Interior (p t) ∧ below E t)) :
    I.canReverse := by
  have cl : IsClosed {x | within E x} := by
    simp only [within,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ce i) continuous_const
  have op : IsOpen {x | below E x} := by
    simp only [below,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (ce i) continuous_const
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter cl) ((inside_open hc).inter op)
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs⟩ ha ht
  · exact fun _ h => ⟨Interior.closed h.1,fun j => (h.2 j).le⟩
  · exact fun _ h => h.1
  · intro x h out inside
    apply out
    refine ⟨inside,fun j => (h.2 j).lt_of_ne ?_⟩
    intro eq
    obtain ⟨T,H⟩ := tail x h.1 h.2 j eq
    rw [eq] at H
    exact fan_hit T H (safe x)
  · intro x h
    by_contra bad
    obtain ⟨T,H⟩ := logic x h.1 h.2 bad
    exact logic_hit T H (safe x)

#print axioms necessary
end TriangleTree
