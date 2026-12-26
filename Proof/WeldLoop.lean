import CompileContext

namespace Welded
open Complexity FiniteDrawing.Compile FiniteDrawing.Compile.Serial
open Bridge.Emit (ones)

theorem form_allFin {X : Type} {s : X → Word} {V : X → Type} {d m : X → ℕ}
    (c : ∀ x, V x ≃ Fin (d x)) (u : ∀ x, Fin (m x) → QF (V x))
    (sz : Computes s (fun x => ones (m x)))
    (h : Computes (Computes.extend s (Computes.num (n:=m)))
      (fun y => form (c y.1) (u y.1 y.2))) :
    Computes s (fun x => form (c x) (allFin (m x) (u x))) := by
  obtain ⟨count,hc,ec⟩ := sz
  obtain ⟨emit,he,ee⟩ := h
  refine ⟨loop count emit,loop_poly hc he,fun x => ?_⟩
  exact loop_ok (c x) count emit (s x) (u x) (ec x) (fun i => ee ⟨x,i⟩)

end Welded
