import IntegerTriangleHardShape
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {α : Type} (D : Data α)

def corners (i : α) := (D i).image Prod.fst
def targets (i : α) := (D i).image Prod.snd
def common (i j : α) := corners D i ∩ corners D j
def joint (i j : α) := i ≠ j ∧ 2 ≤ (common D i j).card
def hinge (i j : α) := i ≠ j ∧ 2 ≤ (targets D i ∩ targets D j).card
def held (p : Point × Point) (i j : α) := hinge D i j ∧ p ∈ D i ∧ p ∈ D j

variable [Fintype α]
def nodes := Finset.univ.biUnion (corners D)
def star (i : α) (p : Point) := Finset.univ.filter (fun j => joint D i j ∧ p ∈ corners D j)

structure Sphere : Prop where
  twice : ∀ i p, p ∈ corners D i → (star D i p).card = 2
  pairs : ∀ i j k, joint D i j → joint D i k → common D i j = common D i k → j = k
  euler : 2 * ((nodes D).card + Fintype.card α) = (∑ i, (corners D i).card) + 4

structure Net : Prop where
  connected : ∀ i j, Relation.ReflTransGen (hinge D) i j
  tree : ∀ h : ℕ → α, (∀ i, hinge D (h i) (h (i+1))) → ∃ i, h i = h (i+2)
  pins : ∀ i j, ∀ p ∈ D i, ∀ q ∈ D j, p.2 = q.2 →
    p = q ∧ Relation.ReflTransGen (held D p) i j

end ContinuousBlooming.Drawings.Integer.Gate
end
