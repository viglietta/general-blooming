import SolverFanBallBlend

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest constrained nonneg negative)
variable {α β : Type} {p : α → Point} {s t : Set α} {x y : Point}

def hull (p : α → Point) (s : Set α) := convexHull ℝ (p '' s)

structure Packet (p : α → Point) (x : Point) (s : Set α) : Prop where
  at_hull : x ∈ hull p s
  minimal : ∀ t ⊆ s, x ∈ hull p t → s ⊆ t

theorem reduce [Fintype α] (h : x ∈ hull p s) :
    ∃ t ⊆ s, Packet p x t := by
  let B (n : ℕ) := ∃ t ⊆ s, x ∈ hull p t ∧ Fintype.card {i // i ∈ t} = n
  have a : ∃ n, B n := ⟨_,s,Subset.rfl,h,rfl⟩
  obtain ⟨u,hu,g,d⟩ := Nat.find_spec a
  refine ⟨u,hu,g,?_⟩
  intro t l m
  by_contra z
  have lt := Fintype.card_lt_of_injective_not_surjective (Set.inclusion l)
    (inclusion_injective l) (by
      intro a
      apply z
      intro i r
      obtain ⟨j,e⟩ := a ⟨i,r⟩
      exact (show j.val = i from congrArg Subtype.val e) ▸ j.property)
  exact lt.not_ge (d.le.trans (Nat.find_min' a ⟨t,l.trans hu,m,rfl⟩))

namespace Packet

theorem some (a : Packet p x s) : s.Nonempty := by
  by_contra h
  have e : s = ∅ := not_nonempty_iff_eq_empty.mp h
  have w := a.at_hull
  simp [e,hull] at w

theorem positive (a : Packet p x s) {g : Point → ℝ} (l : LinearTest g)
    (n : ∀ i ∈ s, 0 ≤ g (p i)) : 0 ≤ g x :=
  nonneg l (by rintro _ ⟨i,h,rfl⟩; exact n i h) a.at_hull

theorem pinned (a : Packet p x s) {g : Point → ℝ} (l : LinearTest g)
    (n : ∀ i ∈ s, 0 ≤ g (p i)) (v : g x = 0) : ∀ i ∈ s, g (p i) = 0 := by
  let t := {i ∈ s | g (p i) = 0}
  have e := (constrained (s:=p '' s) (t:=p '' t) l (by
    rintro _ ⟨i,h,rfl⟩
    exact ⟨n i h,fun r => ⟨i,⟨h,r⟩,rfl⟩⟩) a.at_hull).2 v
  have k := a.minimal t (fun _ h => h.1)
    (convexHull_mono (inter_subset_right (t:=p '' t)) e)
  exact fun _ h => (k h).2

theorem split (a : Packet p x s) (b : Packet p x t) {g : Point → ℝ} (l : LinearTest g)
    (u : ∀ i ∈ s, 0 ≤ g (p i)) (v : ∀ i ∈ t, g (p i) ≤ 0) :
    (∀ i ∈ s, g (p i) = 0) ∧ (∀ i ∈ t, g (p i) = 0) := by
  have k (i) (h : i ∈ t) := neg_nonneg.mpr (v i h)
  have h := le_antisymm (neg_nonneg.mp (b.positive (negative l) k)) (a.positive l u)
  exact ⟨a.pinned l u h,fun i m => neg_eq_zero.mp
    (b.pinned (negative l) k (by simp [h]) i m)⟩

#print axioms split
end Packet
end Quilt
end TriangleTree.Book.Jacket
