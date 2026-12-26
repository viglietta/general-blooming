import SolverSampleShellSpread
import SolverSampleShellRemote

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Polygon Layout

theorem Profile.next_to {n : ℕ} (M : Profile n μ) {i j : Fin (n+1)}
    (h : Nonempty (Corner M.K μ i j)) : ∃ f, i = adj j f := by
  obtain ⟨A⟩ := h
  obtain ⟨s,t,_⟩ := M.F.transported A (p:=0) ⟨le_rfl,zero_le_one⟩
  have e : OnSide M.K j (A.X 0) (A.Y 0) 0 := ⟨s.1,t⟩
  rcases M.F.side_contact (M.A.l j) (M.A.r j) (M.A.distinct j)
      A.different.symm e s with h|h
  · exact ⟨false,h.1.trans (M.left j)⟩
  exact ⟨true,h.1.trans (M.right j)⟩

namespace Spread

variable {n m : ℕ} {α β : Type} (e : α ≃ Fin n) (g : β ≃ Fin m)

theorem kind_rule (i : Fin (2*n+3+1)) :
    kind e i = false ↔ i.val = 2*n ∨ i.val = 2*n+2 := by
  have u (b : Bool) : i = central .left e b ↔
      i.val = if b then 2*n+2 else 2*n := by rw [Fin.ext_iff,spinal]
  unfold kind
  split
  next h =>
    obtain ⟨b,k⟩ := h
    cases b
    · exact iff_of_true rfl (.inl ((u false).mp k))
    exact iff_of_true rfl (.inr ((u true).mp k))
  next h =>
    exact iff_of_false (by decide) (by
      rintro (q|q)
      · exact h ⟨false,(u false).mpr q⟩
      exact h ⟨true,(u true).mpr q⟩)

theorem left_spine (M : Profile (2*n+3) μ)
    {i : Fin (2*n+3+1)} (u : (support .left e).free i) :
    compatible M.K μ ((support .left e).atSide none) false (some (kind e i,i)) := by
  refine ⟨(u _).symm,fun h => ?_⟩
  obtain ⟨f,z⟩ := M.next_to h
  rw [kind,ite_eq_left (show ∃ f, i = central .left e f from ⟨f,z⟩)]

theorem left_bar (M : Profile (2*n+3) μ)
    {i : Fin (2*n+3+1)} (u : (support .left e).free i) (k : α) :
    compatible M.K μ ((support .left e).atSide (some k)) true (some (kind e i,i)) := by
  refine ⟨(u _).symm,fun h => ?_⟩
  obtain ⟨f,z⟩ := M.next_to h
  rw [kind,ite_eq_right (show ¬∃ w, i = central .left e w from by
    rintro ⟨w,r⟩
    exact bar_clear e k f w (z.symm.trans r))]

def link (m : ℕ) : Fin (2*m+3+1) := ⟨2*m+2,by omega⟩

theorem link_free : (support .right g).free (link m) := by
  rw [free_iff]
  change 2*m+2 ≠ 2*m ∧ (2*m+2 < 2*m → _)
  omega

#print axioms left_spine
#print axioms left_bar
#print axioms link_free
end Spread
end TriangleTree.Book.Jacket
