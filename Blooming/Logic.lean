import Decode
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith

namespace FreeNet
noncomputable section

variable {E V : Type}

inductive Gate (E : Type)
  | both (h l r : E)
  | any (a b c : E)
  | unary (e : E)
  | idle

namespace Gate

def holds : Gate E → (E → Prop) → Prop
  | .both h l r, f => f h ∨ (f l ∧ f r)
  | .any a b c, f => f a ∨ f b ∨ f c
  | .unary e, f => f e
  | .idle, _ => True

def protectedPair : Gate E → (E → Prop) → Prop
  | .any a _ c, f => ¬(f a ∧ f c)
  | _, _ => True

def tests : Gate E → (E → Prop) → ℝ → ℝ → Prop
  | .both h l r, f, d, z => (z ≤ d → f h) ∧ (-d ≤ z → f l ∧ f r)
  | .any a b c, f, d, z =>
      (z ≤ -1+d → f a) ∧ (-1-d ≤ z → z ≤ 1+d → f b) ∧ (1-d ≤ z → f c)
  | .unary e, f, _, _ => f e
  | .idle, _, _, _ => True

theorem mono {g : Gate E} {f k : E → Prop} {d z : ℝ}
    (h : g.tests f d z) (imp : ∀ i, f i → k i) : g.tests k d z := by
  cases g <;> simp only [tests] at * <;> grind

theorem sound {g : Gate E} {f : E → Prop} {d z : ℝ}
    (h : g.tests f d z) (hd : 0 ≤ d) : g.holds f := by
  cases g <;> simp only [holds, tests] at * <;> grind

def park (g : Gate E) (f : E → Prop) : ℝ := by
  classical
  exact match g with
    | .both h _ _ => if f h then -2 else 2
    | .any a b _ => if f a then -2 else if f b then 0 else 2
    | _ => 0

theorem parked {g : Gate E} {f : E → Prop} (h : g.holds f) :
    |g.park f| ≤ 2 ∧ g.tests f (1/2) (g.park f) := by
  classical
  cases g <;> simp only [holds, tests, park, abs_le] at * <;> (try split_ifs) <;> grind

theorem slide {g : Gate E} {f : E → Prop} {x y z : ℝ}
    (prot : g.protectedPair f) (hx : g.tests f (1/2) x) (hy : g.tests f (1/2) y)
    (hz : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) : g.tests f (1/2) z := by
  cases g <;> simp only [protectedPair, tests] at * <;> grind

end Gate

structure Network (E V : Type) where
  gate : V → Gate E
  pos : V → E → Bool

def enc (a : E → Bool) (i : E) : ℝ := if a i then 2 else -2

theorem enc_bound (a : E → Bool) (i : E) : |enc a i| ≤ 2 := by
  unfold enc
  split <;> simp

theorem enc_done (a : E → Bool) : Completes (enc a) a := by
  intro i
  cases h : a i <;> simp [enc, h]

def mix (x y t : ℝ) := (1-t)*x + t*y

theorem between {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    (x ≤ mix x y t ∧ mix x y t ≤ y) ∨ (y ≤ mix x y t ∧ mix x y t ≤ x) := by
  obtain ⟨h, k⟩ := ht
  unfold mix
  rcases le_total x y with le|ge
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

theorem mix_bound {x y t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) : |mix x y t| ≤ 2 := by
  rw [abs_le] at *
  have := between ht x y
  grind

namespace Network

variable (G : Network E V)

def inward (a : E → Bool) (j : V) (i : E) : Prop := a i = G.pos j i

def legal (a : E → Bool) := ∀ j, (G.gate j).holds (G.inward a j)
def protectedOR := ∀ a, G.legal a → ∀ j, (G.gate j).protectedPair (G.inward a j)

def score (x : E → ℝ) (j : V) (i : E) : ℝ := if G.pos j i then x i else -x i

def selectors (a : E → Bool) (j : V) := (G.gate j).park (G.inward a j)

theorem sign {x : E → ℝ} {a : E → Bool} (h : Completes x a) (j : V) (i : E)
    (hpos : 1 < G.score x j i) : G.inward a j i := by
  unfold score at hpos
  unfold inward
  cases he : G.pos j i <;> simp [he] at hpos
  · exact (h i).2 (by linarith)
  · exact (h i).1 (by linarith)

theorem score_enc {a : E → Bool} {j : V} {i : E} (h : G.inward a j i) :
    G.score (enc a) j i = 2 := by
  unfold inward at h
  cases he : G.pos j i <;> simp [score, enc, h, he]

theorem common {a b : E → Bool} (h : Flip G.legal a b) (j : V) :
    (G.gate j).holds (fun i => G.inward a j i ∧ G.inward b j i) := by
  obtain ⟨ha,hb,k,diff,eq⟩ := h
  have mono : ∀ (f : E → Prop), (G.gate j).holds f →
      (∀ i, f i → G.inward a j i ∧ G.inward b j i) →
      (G.gate j).holds (fun i => G.inward a j i ∧ G.inward b j i) := by
    generalize G.gate j = g
    cases g <;> simp only [Gate.holds] <;> grind
  by_cases ok : a k = G.pos j k
  · apply mono _ (hb j)
    intro i hi
    refine ⟨?_,hi⟩
    unfold inward at hi ⊢
    by_cases hk : i = k
    · subst i; exact ok
    · exact (eq i hk).trans hi
  · apply mono _ (ha j)
    intro i hi
    refine ⟨hi,?_⟩
    unfold inward at hi ⊢
    exact (eq i (by rintro rfl; contradiction)).symm.trans hi

end Network
end
end FreeNet
