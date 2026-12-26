import SolverTreeCut
import SolverTreeLocal

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rim
variable {α ι κ : Type} {F B : Rooted ι} {a : κ → Bool × ι} {s : ι → Set α}
    {u : κ → Bool → α} {v : Bool → α}

namespace Fit
variable (h : Fit F B a s u v)
include h

theorem back (i j : ι) (e : B.step i j) : edge (s i) (s j) := by
  rcases (h.common i j).mp (.inl e) with t|t
  · exact h.front.shared i j t
  exact (h.front.shared j i t).symm

theorem frame : Frame (jacket F B a) (mesh a s u v) := by
  refine ⟨h.triangular,h.uses,?_⟩
  apply Rooted.on_mount
  · apply Rooted.on_join
    · apply Rooted.on_join
      · exact fun i j w => (h.front.shared i j w).map (faithful _)
      · apply Rooted.on_line
        exact across (by intro e; exact Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj e)))
      exact base ((faithful _).comp h.seam) (fun b => ⟨v b,h.bridge b,rfl⟩)
    · exact fun i j w => (h.back i j w).map (faithful _)
    exact far ((faithful _).comp h.seam) (fun b => ⟨v b,h.bridge b,rfl⟩)
  · intro k
    apply Rooted.on_line
    exact across (by intro e; cases e)
  exact h.attached

variable [Fintype ι] [Fintype κ] [Fintype α]

omit h in
theorem vertex_count (q : Fintype.card α = Fintype.card ι + 2) :
    Fintype.card (Panel ι κ) + 2 = Fintype.card (Label α κ) := by
  rw [count]
  simp [Label,q]
  omega

def patch (q : Fintype.card α = Fintype.card ι + 2) :
    Patch (Panel ι κ) (Label α κ) :=
  h.frame.patch ((vertex_count q).le)

#print axioms frame
#print axioms patch
end Fit
end Rim
end
end TriangleTree.Growth
