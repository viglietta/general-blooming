import ShellNetDrawing

namespace SaddleShell
noncomputable section
open Set Real Relation

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F}

structure LabelledTree (C : Cuts F) : Prop where
  finite : Finite (Cuts.Id F)
  covers : F.skin = {R | ∃ l, C.Lies R l}
  facets : ∀ d, PlanarFace (C.polygon d) ∧ HasTriangle (C.polygon d) ∧
    ∃ V : Set Point, V.Finite ∧ C.polygon d = convexHull ℝ V ∧
      ∀ P ∈ V, IsCorner (C.polygon d) P
  degree : ∀ R, {d | C.Lies R d}.Finite ∧ {d | C.Lies R d}.ncard ≤ 4
  connected : ∀ d e, ReflTransGen C.Adjacent d e
  acyclic : ∀ f : ℕ → Cuts.Id F, (∀ n, C.Adjacent (f n) (f (n+1))) →
    ∃ n, f n = f (n+2)
  radius : ∀ d, C.parent (C.parent (C.parent d)) = Cuts.rootId
  hinges : ∀ d e, C.Adjacent d e → Cuts.Segment (C.Joint d e)

theorem labelled_tree [Finite ι] (C : Cuts F) : LabelledTree C where
  finite := Cuts.finite_labels
  covers := C.all_points
  facets := C.sharp_polygon
  degree := C.degree_four
  connected := C.connected
  acyclic := C.acyclic
  radius := C.height_three
  hinges _ _ h := C.hinge_segment h

structure StrictDrawing (C : Cuts F) (draw : Cuts.Id F → Point → ℝ × ℝ) : Prop where
  tree : LabelledTree C
  rigid : ∀ d, ∀ P ∈ C.polygon d, ∀ Q ∈ C.polygon d,
    dist2 (draw d P) (draw d Q) = sqDist P Q
  convex : ∀ d, Convex ℝ (draw d '' C.polygon d)
  exact_contacts : ∀ d e, ∀ P ∈ C.polygon d, ∀ Q ∈ C.polygon e,
    draw d P = draw e Q ↔ P = Q ∧ C.SameCopy P d e

theorem strict_drawing [Finite ι] (B : Docking A C)
    (safe : A.Safe C (fun _ => π)) : StrictDrawing C B.draw where
  tree := labelled_tree C
  rigid _ _ hp _ hq := B.planar_rigid hp hq
  convex := B.planar_convex
  exact_contacts _ _ _ hp _ hq := B.planar_exact safe hp hq

theorem labelled_shell [Fintype ι] (S : Schedule A C) (B : Docking A C) :
    StrictDrawing C B.draw ∧
    (∃ b : Metric.closedBall center3 (1/2) ≃ₜ F.solid,
     ∃ s : Metric.sphere center3 (1/2) ≃ₜ F.skin,
       ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point)) ∧
    ∃ M : Motion B, ∀ u ∈ Ioc (0:ℝ) 4, ∀ m n (a : C.Mark m) (b : C.Mark n)
      (d : Cuts.Label F m) (e : Cuts.Label F n), a.on d → b.on e →
      (M.move a u = M.move b u ↔
        (F.panel m).physical a.pos = (F.panel n).physical b.pos ∧
        C.SameCopy ((F.panel m).physical a.pos) ⟨m,d⟩ ⟨n,e⟩) := by
  have hs := S.safe 1 ⟨zero_le_one,le_rfl⟩
  rw [S.finish] at hs
  exact ⟨strict_drawing B hs,F.geometric_ball,S.motion B,
    fun _ hu _ _ _ _ _ _ ha hb => (S.motion B).exact_contact hu ha hb⟩

end
end SaddleShell
