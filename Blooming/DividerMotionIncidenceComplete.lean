import DividerMotionIncidenceLine

noncomputable section
namespace SaddleShell.DividerMotion
open Set ActualFaces Crease JointLine

def CommonFace (S T : Set Point) : Prop :=
  ProperFace S (S ∩ T) ∧ ProperFace T (S ∩ T) ∧ (
    S ∩ T = ∅ ∨
    (∃ P, S ∩ T = {P} ∧ IsCorner S P ∧ IsCorner T P) ∨
    (∃ P Q, P ≠ Q ∧ S ∩ T = (fun t => mix3 P Q t) '' UnitRange ∧
      IsCorner S P ∧ IsCorner S Q ∧ IsCorner T P ∧ IsCorner T Q ∧
      ∀ t ∈ Ioo (0:ℝ) 1, ¬IsCorner S (mix3 P Q t) ∧ ¬IsCorner T (mix3 P Q t)))

theorem no_mid_corner {P Q : Point} {S : Set Point} {t : ℝ} (h : P ≠ Q) (hp : P ∈ S)
    (hq : Q ∈ S) (ht : t ∈ Ioo (0:ℝ) 1) : ¬ IsCorner S (mix3 P Q t) := by
  intro hj
  obtain ⟨a,b⟩ := hj.2 P hp Q hq t ht rfl
  exact h (a.trans b.symm)

theorem classify {S T : Set Point} (hs : PlanarFace S) (ht : PlanarFace T)
    (cs : IsCompact S) (ct : IsCompact T)
    (hg : (S ∩ T).Nonempty → ¬ PlanarFace (S ∪ T))
    (h : ProperFace S (S ∩ T) ∧ ProperFace T (S ∩ T)) : CommonFace S T := by
  refine ⟨h.1,h.2,?_⟩
  by_cases ne : (S ∩ T).Nonempty
  · right
    obtain ⟨D,hd⟩ := line hs ht (hg ne) ne
    have hc : Continuous (dot3 D) := by unfold dot3; fun_prop
    obtain ⟨P,hp,lo⟩ := (cs.inter ct).exists_isMinOn ne hc.continuousOn
    obtain ⟨Q,hq,up⟩ := (cs.inter ct).exists_isMaxOn ne hc.continuousOn
    obtain ⟨a,b⟩ := endpoints h.1 hd hp hq lo up
    obtain ⟨c,d⟩ := endpoints h.2 hd hp hq lo up
    by_cases he : P = Q
    · subst Q
      left
      exact ⟨P,Subset.antisymm (fun _ hx => hd hx hp (le_antisymm (up hx) (lo hx)))
        (singleton_subset_iff.mpr hp),a,c⟩
    right
    exact ⟨P,Q,he,JointLine.span h.1.2.1 hd hp hq lo up he,a,b,c,d,fun _ ht =>
      ⟨no_mid_corner he hp.1 hq.1 ht,no_mid_corner he hp.2 hq.2 ht⟩⟩
  exact Or.inl (not_nonempty_iff_eq_empty.mp ne)

end SaddleShell.DividerMotion

namespace FreeNet.Distributed
open SaddleShell SaddleShell.DividerMotion Set Real
namespace DividerTree.Slabs.Actual
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

theorem compact_face (G : T.Physical) (d : X.layout.Face) : IsCompact (X.polygon d) := by
  obtain ⟨_,_,_,fin,eq⟩ := X.faces G d
  exact eq.symm ▸ fin.isCompact_convexHull ℝ

theorem incidence (G : T.Physical) (h0 : T.Safe 0) {d e : X.layout.Face} (h : d ≠ e) :
    CommonFace (X.polygon d) (X.polygon e) :=
  classify (X.faces G d).2.1 (X.faces G e).2.1 (X.compact_face G d) (X.compact_face G e)
    (X.genuine G h0 h) (X.face_to_face G h0 h)
end DividerTree.Slabs.Actual

namespace Twelve.Scheme.Launch.Track
variable {n : ℕ} {I : SingleCut.Instance n} {r D μ δ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {L : Z.Launch S} (T : L.Track)
    (g : T.A.build.Good μ L.η δ)

theorem incidence (h : L.σ ≤ π/3) {d e : (T.shell g).layout.Face} (hde : d ≠ e) :
    CommonFace ((T.shell g).polygon d) ((T.shell g).polygon e) :=
  (T.shell g).incidence g.physical (T.folded g h) hde

#print axioms incidence
end Twelve.Scheme.Launch.Track
end FreeNet.Distributed
