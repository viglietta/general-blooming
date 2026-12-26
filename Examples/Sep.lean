import SepSpace

noncomputable section
namespace SmallLock.SepCert
open ContinuousBlooming.Drawings.Integer
open SaddleShell FiniteDrawing SaddleShell.ActualFaces

set_option maxHeartbeats 600000

variable {α : Type} {D : Data α} (h : SepCert D)
include h

theorem nonplanar (i j : α) (ne : i ≠ j) : ¬PlanarFace (polygon D i ∪ polygon D j) := by
  obtain ⟨x, hx, y, hy, z, hz, w, hw, vol⟩ := h.volume i j ne
  have sub : Gate.points D false i ∪ Gate.points D false j ⊆ polygon D i ∪ polygon D j :=
    Set.union_subset_union (subset_convexHull ℝ _) (subset_convexHull ℝ _)
  exact nonplanar4 (sub hx) (sub hy) (sub hz) (sub hw) vol

theorem planar (i : α) : PlanarFace (polygon D i) := by
  obtain ⟨f, n, z⟩ := h.plane i
  obtain ⟨x, hx, _⟩ := h.triple i
  exact f.plane n z x hx

theorem proper (i j : α) (ne : i ≠ j) :
    ProperFace (polygon D i) (polygon D i ∩ polygon D j) := by
  obtain ⟨f, a, b, w⟩ := h.separate false i j ne
  exact f.proper a (fun y hy => (b y hy).1) (w rfl)

theorem geo : Gate.Geo D ∧ ∀ i j, i ≠ j → ¬PlanarFace (polygon D i ∪ polygon D j) := by
  refine ⟨⟨h.planar, ?_, ?_, h.rigid, ?_, fun i j ne _ => h.nonplanar i j ne, ?_⟩, h.nonplanar⟩
  · intro i
    obtain ⟨x, hx, y, hy, z, hz, good⟩ := h.triple i
    exact good.triangle (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
      (subset_convexHull ℝ _ hz)
  · intro i x hx
    obtain ⟨f, zero, strict⟩ := h.expose i x hx
    exact f.corner hx zero strict
  · intro i j ne
    have compact (k : α) : IsCompact (polygon D k) :=
      ((D k).finite_toSet.image Prod.fst).isCompact_convexHull ℝ
    exact DividerMotion.classify (h.planar i) (h.planar j) (compact i) (compact j)
      (fun _ => h.nonplanar i j ne) ⟨h.proper i j ne, by rw [Set.inter_comm]; exact h.proper j i ne.symm⟩
  · intro i j ne
    obtain ⟨f, a, b, _⟩ := h.separate true i j ne
    exact f.cover a (fun y hy => (b y hy).1)

end SmallLock.SepCert
end
