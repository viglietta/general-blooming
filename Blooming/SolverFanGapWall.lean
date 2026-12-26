import SolverFanGapDiagonal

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

namespace Packet
variable (a : Packet (point M) x S) (c : Packet (point M) x T)
include a c

theorem diagonal (h : S ⊆ half i 0) (k : T ⊆ half i 1) : Share S T := by
  rw [half0] at h
  rw [half1] at k
  have v (w : Pin n) (m : w ∈ S) : 0 ≤ Diagonal.value M i (point M w) := by
    rcases h m with rfl|rfl|rfl
    · exact (Diagonal.start _ _).ge
    · exact (Diagonal.positive _ _).le
    exact (Diagonal.stop _ _).ge
  have u (w : Pin n) (m : w ∈ T) : Diagonal.value M i (point M w) ≤ 0 := by
    rcases k m with rfl|rfl|rfl
    · exact (Diagonal.start _ _).le
    · exact (Diagonal.stop _ _).le
    exact (Diagonal.negative _ _).le
  have w := a.split c (Diagonal.linear M i) v u
  apply a.three c (exposed M) _ _ _ h
  intro p m
  have e := w.2 p m
  rcases k m with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inr rfl)
  exact ((Diagonal.negative _ _).ne e).elim

theorem wall_halves {u v : Fin 2} (h : S ⊆ half i u) (k : T ⊆ half j v) :
    Share S T := by
  by_cases e : i = j
  · subst j
    by_cases r : u = v
    · subst v
      exact same_tri a c (pairIDs (endpoint i) u) h k
    fin_cases u <;> fin_cases v
    · exact (r rfl).elim
    · exact a.diagonal c h k
    · exact (c.diagonal a k h).symm
    exact (r rfl).elim
  exact a.adjacent c (half_on h) (half_on k) e

#print axioms wall_halves
end Packet
end Quilt
end TriangleTree.Book.Jacket
