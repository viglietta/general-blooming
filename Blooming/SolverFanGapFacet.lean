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

def Cap (b : Bool) (S : Set (Pin n)) := ∀ w ∈ S, w.1 = b
def Wall (i : Fin (n+1)) (S : Set (Pin n)) := ∀ w ∈ S, w.2 = i ∨ w.2 = i+1

namespace Packet
variable (a : Packet (point M) x S) (c : Packet (point M) x T)
include a c

theorem match_level (h : Cap b S) : Cap b T := by
  have z := c.split a (level_test b) (fun j _ => level_ok M _ j)
    (fun j m => ((level_zero M b j).mpr (h j m)).le)
  exact fun w m => (level_zero M b w).mp (z.1 w m)

theorem match_wall (h : Wall i S) : Wall i T := by
  have z := c.split a (slack_test M i) (fun j _ => slack_ok M _ j)
    (fun j m => ((slack_zero M i j).mpr (h j m)).le)
  exact fun w m => (slack_zero M i w).mp (z.1 w m)

theorem narrow_row (h : Cap b S) (r : ∀ w ∈ S, w.2 = i ∨ w.2 = j)
    (t : ∀ w ∈ T, w.2 = i ∨ w.2 = j) : Share S T := by
  have z (u : Set (Pin n)) (k : Cap b u) (l : ∀ w ∈ u, w.2 = i ∨ w.2 = j) :
      u ⊆ {(b,i),(b,j),(b,i)} := by
    intro w m
    rcases l w m with e|e
    · exact .inl (Prod.ext (k w m) e)
    exact .inr (.inl (Prod.ext (k w m) e))
  exact a.three c (exposed M) _ _ _ (z S h r) (z T (a.match_level c h) t)

theorem corner (h : Cap b S) (k : Wall i T) : Share S T :=
  a.narrow_row c h (c.match_wall a k) k

theorem narrow_col (h : ∀ w ∈ S, w.2 = i) (k : ∀ w ∈ T, w.2 = i) : Share S T := by
  have z (u : Set (Pin n)) (l : ∀ w ∈ u, w.2 = i) :
      u ⊆ {(false,i),(true,i),(false,i)} := by
    rintro ⟨b,j⟩ m
    have p : j = i := l _ m
    subst j
    cases b
    · exact .inl rfl
    exact .inr (.inl rfl)
  exact a.three c (exposed M) _ _ _ (z S h) (z T k)

theorem adjacent (h : Wall i S) (k : Wall j T) (e : i ≠ j) : Share S T := by
  have d : i+1 ≠ j+1 := fun z => e (add_right_cancel z)
  have v : i = j+1 → i+1 ≠ j := by
    intro y
    have q := M.A.distinct i
    rw [M.left,M.right,y,add_sub_cancel_right] at q
    rw [y]
    exact q.symm
  obtain ⟨w,m⟩ := a.some
  have f (u : Pin n) (l : u.2 = i ∨ u.2 = i+1) (r : u.2 = j ∨ u.2 = j+1) :
      u.2 = w.2 := by
    have g := h w m
    have y := c.match_wall a k w m
    grind
  exact a.narrow_col c (fun u q => f _ (h u q) (c.match_wall a k u q))
    (fun u q => f _ (a.match_wall c h u q) (k u q))

#print axioms adjacent
end Packet
end Quilt
end TriangleTree.Book.Jacket
