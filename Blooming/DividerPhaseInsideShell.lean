import DividerPhaseInsideTest
import DividerMotionDrawing

noncomputable section
namespace SaddleShell.DividerMotion.Tree
open ActualFaces
variable {ι : Type} {μ t : ℝ} {T : Tree ι μ t} {i j : ι} {P : Point}

theorem Physical.only (G : T.Physical) (h0 : T.Safe 0)
    {α : Type*} (f : ∀ i, (T.plate i).Face → α)
    {a : (T.plate i).Face} {b : (T.plate j).Face}
    (hx : P ∈ relativeInterior a.polygon) (hy : P ∈ b.polygon) :
    f i a = f j b := by
  by_cases h : i = j
  · subst j
    exact congrArg (f i) (Plate.Face.only_face (G.sized i) hx hy)
  obtain ⟨X,hX,rfl⟩ := member hx
  obtain ⟨Y,hY,eq⟩ := hy
  have aX := Plate.Face.within hX
  have bY := Plate.Face.within hY
  by_cases e : T.edge i j
  · let F := T.fit _ _ e
    have m : ((T.plate i).K F.parent).shift < 0 :=
      neg_pos.mp (F.pShift.symm ▸ ((T.joint j).initial.size (T.plate i).thick).1)
    exact (Plate.Face.no_join (G.sized i) m hx (F.closed aX bY eq.symm).1).elim
  by_cases e' : T.edge j i
  · let F := T.fit _ _ e'
    have m : ((T.plate i).K F.child).shift < 0 :=
      neg_pos.mp (F.cShift.symm ▸ ((T.joint i).initial.size (T.plate i).thick).1)
    exact (Plate.Face.no_join (G.sized i) m hx (F.closed bY aX eq).2.1).elim
  exact (T.cells_far h0 ⟨h,e,e'⟩ aX bY eq.symm).elim

end SaddleShell.DividerMotion.Tree

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t u : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)
  {d e : X.layout.Face} {P Q : Point}

theorem only (G : T.Physical) (h0 : T.Safe 0)
    (hx : P ∈ relativeInterior (X.polygon d)) (hy : P ∈ X.polygon e) : d = e := by
  have h := G.only h0 X.name (a := (X.unpack d).2) (b := (X.unpack e).2) hx hy
  rwa [X.name_unpack,X.name_unpack] at h

theorem avoid {α : Type*} (G : T.Physical) (h0 : T.Safe 0)
    {f : X.layout.Face → Point → α}
    (safe : ∀ d e, ∀ p ∈ X.polygon d, ∀ q ∈ X.polygon e, f d p = f e q → p = q)
    (ne : d ≠ e) (hx : P ∈ relativeInterior (X.polygon d)) (hy : Q ∈ X.polygon e) :
    f d P ≠ f e Q := by
  intro eq
  obtain rfl := safe _ _ _ (member hx) _ hy eq
  exact ne (X.only G h0 hx hy)

theorem draw_avoid (G : T.Physical) (h0 : T.Safe 0) (s : X.StrictDrawing)
    (ne : d ≠ e) (hx : P ∈ relativeInterior (X.polygon d)) (hy : Q ∈ X.polygon e) :
    X.draw d P ≠ X.draw e Q :=
  X.avoid G h0 (f := X.draw)
    (fun i j _ hi _ hj eq => ((s.exact_contacts i j _ hi _ hj).mp eq).1) ne hx hy

theorem moving_avoid (G : T.Physical) (h0 : T.Safe 0) (s : X.ExactBloom)
    (ne : d ≠ e) (hx : P ∈ relativeInterior (X.polygon d)) (hy : Q ∈ X.polygon e)
    (hu : u ∈ Icc (0:ℝ) 4) : X.move d P u ≠ X.move e Q u := by
  apply X.avoid G h0 (f := fun i p => X.move i p u) _ ne hx hy
  intro i j p hp r hr eq
  rcases hu.1.eq_or_lt with h|h
  · subst u
    rwa [s.start _ _ hp,s.start _ _ hr] at eq
  exact ((s.exact_contacts i j p hp r hr u ⟨h,hu.2⟩).mp eq).1

#print axioms only
#print axioms avoid
#print axioms draw_avoid
#print axioms moving_avoid
end FreeNet.Distributed.DividerTree.Slabs.Actual
