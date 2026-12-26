import SolverTriangularAxisPages
import SolverTriangularClosure

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity
open Bridge.Emit (ones)
open BoxCut (Site)
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {M N : Site n → ℕ} {q : ∀ a : Site n, Fin (n a.1) → Polar.Table}
    {extra : ∀ x, Menu.Book (n x)}

theorem saturation (hn : Space s (fun x => ones (n x))) (pos : ∀ x, 0 < n x)
    (hM : Short (Polar.request s n) M) (hN : Short (Polar.request s n) N)
    (hq : Param.AxisAccess (Polar.request s n) q) (he : Menu.Pages s extra) :
    ∃ m : ∀ x, Menu.Book (n x), ∃ p D, Menu.Pages s m ∧ RootList s p D ∧
      ∀ x, Menu.Includes (m x) (extra x) ∧ Menu.Captures (m x) (p x) ∧
        Saturated (m x) (fun i => M ⟨x,i⟩) (fun i => N ⟨x,i⟩) (fun i => q ⟨x,i⟩) := by
  obtain ⟨book,fast,roots⟩ := pages hn hM hN hq
  let m (x : X) : Menu.Book (n x) := fun i => (extra x i).union (book x i)
  have read : Menu.Pages s m := Menu.Read.union he fast
  obtain ⟨p,D,hp,cover⟩ := Menu.capture hn pos read
  refine ⟨m,p,D,read,hp,fun x => ⟨fun _ _ _ h => Menu.root_union.mpr (.inl h),cover x,?_⟩⟩
  intro k i lt z y h
  exact Menu.root_union.mpr (.inr ((roots x i z y).mpr ⟨k,lt,h⟩))

#print axioms saturation
end
end Bridge.Workspace.Triangular.LocalAxis
