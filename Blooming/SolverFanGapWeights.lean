import SolverFanGapPoint

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest)
open Casing (depth endpoint node pairIDs)
open Fill (Mesh index)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {μ : ℝ} {ι : Type}
    {M : Profile n μ} {x : Point} {S T : Set (Pin n)}
    {b : Bool} {i j : Fin (n+1)}

def hits (u : ℝ) (b : Bool) := if b then u ≠ 0 else u ≠ 1

theorem has_hit (u : ℝ) : ∃ b, hits u b := by
  by_cases t : u = 0
  · exact ⟨false,by rw [t]; exact zero_ne_one⟩
  exact ⟨true,t⟩

theorem hits_reverse {u : ℝ} (h : hits u b) : hits (1-u) (!b) := by
  cases b <;> simp [hits] at h ⊢ <;> grind

namespace Packet
theorem flat {α : Type} {p : α → Point} {s : Set α} (a : Packet p x s)
    {f : Point → ℝ} (l : LinearTest f) (e : ∀ w ∈ s, f (p w) = 0) : f x = 0 := by
  have k := a.positive (FanSample.Deck.negative l) (fun w h => neg_nonneg.mpr (e w h).le)
  exact le_antisymm (neg_nonneg.mp k) (a.positive l (fun w h => (e w h).ge))

variable {u z : ℝ} (a : Packet (point M) (M.A.edge i u z) S)
include a

theorem has_row (v : hits z b) : ∃ w ∈ S, w.1 = b := by
  by_contra! h
  have e := a.flat (level_test (!b)) (fun w m => (level_zero M _ _).mpr (by
    have g := h w m
    cases b <;> cases r : w.1 <;> simp [r] at g ⊢))
  change (if (!b) then 1-z else z) = 0 at e
  cases b
  · exact v (sub_eq_zero.mp e).symm
  exact v e

theorem goes (hu : u ∈ UnitRange) (hz : z ∈ UnitRange) :
    ∀ w ∈ S, w.2 = i ∨ w.2 = i+1 := by
  have h : slack M i (M.A.edge i u z) = 0 := (M.A.edge_on M.F i hu hz).2
  exact fun w m => (slack_zero M i w).mp
    (a.pinned (slack_test M i) (fun w _ => slack_ok M i w) h w m)

theorem has_column (hu : u ∈ UnitRange) (hz : z ∈ UnitRange) (v : hits u b) :
    ∃ w ∈ S, w.2 = endpoint i b := by
  by_contra! h
  cases b
  · have m : ∀ w ∈ S, w.2 = i+1 := fun w e => (a.goes hu hz w e).resolve_left (h w e)
    have q := a.flat (slack_test M (M.A.right i)) (fun w e => (slack_zero M _ _).mpr
      (.inl ((m _ e).trans (M.right i).symm)))
    rcases M.A.edge_meets M.F (M.A.r i).different hu hz q with ⟨e,_⟩|⟨_,e⟩
    · exact (M.A.distinct i) e.symm
    exact v e
  have m : ∀ w ∈ S, w.2 = i := fun w e => (a.goes hu hz w e).resolve_right (h w e)
  have q := a.flat (slack_test M (M.A.left i)) (fun w e => (slack_zero M _ _).mpr
    (.inr (by rw [M.left,sub_add_cancel,m _ e])))
  rcases M.A.edge_meets M.F (M.A.l i).different hu hz q with ⟨_,e⟩|⟨e,_⟩
  · exact v e
  exact (M.A.distinct i) e

#print axioms has_column
end Packet
end Quilt
end TriangleTree.Book.Jacket
