import Paths
import Mathlib.Tactic.DeriveFintype

namespace FreeNet
noncomputable section
inductive Aux | s | t | u | v | w | g | p | q
  deriving Fintype, DecidableEq
open Aux
abbrev State (E V : Type) := Board E V × (Aux → ℝ)
variable {E V : Type}

def ClosedBox (p : State E V) := (∀ i, |p.1.1 i| ≤ 4) ∧
    (∀ j, |p.1.2 j| ≤ 4) ∧ ∀ k, |p.2 k| ≤ 4
def Interior (p : State E V) := (∀ i, |p.1.1 i| < 4) ∧
    (∀ j, |p.1.2 j| < 4) ∧ ∀ k, |p.2 k| < 4

def Near (p r : State E V) := (∀ i, |p.1.1 i - r.1.1 i| ≤ 1/2) ∧
    (∀ j, |p.1.2 j - r.1.2 j| ≤ 1/2) ∧ ∀ k, |p.2 k - r.2 k| ≤ 1/2

def Walls (x upper lower : ℝ) :=
  (x = 4 → 4 < |upper|) ∧ (x = -4 → 4 < |lower|)

def barriers (j₀ : V) (p : State E V) :=
  (∀ i, Walls (p.1.1 i) (p.2 Aux.p) (p.2 q)) ∧
  (∀ k, k = u ∨ k = v ∨ k = w → Walls (p.2 k) (p.2 Aux.p) (p.2 q)) ∧
  (∀ k, k = s ∨ k = t → Walls (p.2 k) (p.2 g) (p.1.2 j₀)) ∧
  (∀ k, k = Aux.p ∨ k = q → Walls (p.2 k) (p.2 s) (p.2 t)) ∧
  (∀ j, Walls (p.1.2 j) (p.2 v) (p.2 w)) ∧
  (p.2 g = -4 → 4 < |p.2 u|) ∧
  (p.2 g = 4 → ∀ i, |p.1.1 i| ≤ 4 → 1 < p.1.1 i)

theorem Walls.strict {x y z : ℝ} (h : Walls x y z)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hz : |z| ≤ 4) : |x| < 4 := by
  rw [abs_le] at hx
  rw [abs_lt]
  unfold Walls at h
  grind

theorem exit_positive {j₀ : V} {p : State E V} (h : barriers j₀ p)
    (hc : ClosedBox p) (hout : ¬Interior p) : ∀ i, 1 < p.1.1 i := by
  obtain ⟨he,hu,hs,hp,hb,hg,go⟩ := h
  obtain ⟨x,y,z⟩ := hc
  apply fun hg4 i => go hg4 i (x i)
  by_contra ng
  apply hout
  refine ⟨fun i => (he i).strict (x i) (z _) (z _),
    fun j => (hb j).strict (y j) (z _) (z _), ?_⟩
  intro k
  rcases k with _|_|_|_|_|_|_|_
  · exact (hs _ (.inl rfl)).strict (z _) (z _) (y _)
  · exact (hs _ (.inr rfl)).strict (z _) (z _) (y _)
  · exact (hu _ (.inl rfl)).strict (z _) (z _) (z _)
  · exact (hu _ (.inr (.inl rfl))).strict (z _) (z _) (z _)
  · exact (hu _ (.inr (.inr rfl))).strict (z _) (z _) (z _)
  · have h₁ := abs_le.mp (z g)
    have h₂ := z u
    rw [abs_lt]
    grind
  · exact (hp _ (.inl rfl)).strict (z _) (z _) (z _)
  · exact (hp _ (.inr rfl)).strict (z _) (z _) (z _)

namespace Network
variable (G : Network E V)

def avoids (j₀ : V) (p : State E V) := barriers j₀ p ∧ ∀ j, |p.1.2 j| ≤ 4 →
    (G.gate j).tests (fun i => |p.1.1 i| ≤ 4 → 1 < G.score p.1.1 j i) 0 (p.1.2 j)

def clear (j₀ : V) : Set (State E V) := {p |
    ((∀ i, |p.1.1 i| ≤ 5) ∧ (∀ j, |p.1.2 j| ≤ 5) ∧ (∀ k, |p.2 k| ≤ 5)) ∧
    ∀ r, Near p r → G.avoids j₀ r}

def start (a : E → Bool) : State E V := (G.posed a, fun _ => 0)
def released : State E V := ((fun _ => 5, fun _ => 5), fun _ => 5)

theorem start_in (a : E → Bool) (ha : G.legal a) : Interior (G.start a) :=
  ⟨fun i => lt_of_le_of_lt (enc_bound _ i) (by norm_num),
   fun j => lt_of_le_of_lt (G.initial ha j).1 (by norm_num), fun _ => by simp [start]⟩

theorem safe_bits {j₀ : V} {p : State E V} (h : G.avoids j₀ p)
    (hc : ClosedBox p) (a : E → Bool) (ha : Completes p.1.1 a) : G.legal a := by
  intro j
  exact Gate.sound (Gate.mono (h.2 j (hc.2.1 j))
    (fun i hi => G.sign ha j i (hi (hc.1 i)))) le_rfl

end Network
end
end FreeNet
