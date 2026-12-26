import DividerMotionGeometry
import ActualFacesJoints

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {ι : Type} {μ t s : ℝ} {A B : Plate μ t} {J : Joint}
  {P Q : Point} {T : Tree ι μ t} {i j : ι}

namespace Plate

def volume (A : Plate μ t) := A.physical '' cell A.K

theorem Face.volume {a : A.Face} (h : P ∈ a.polygon) : P ∈ A.volume := by
  obtain ⟨Z,hz,rfl⟩ := h
  exact ⟨_,within hz,rfl⟩

theorem Face.chord {a : A.Face} (hp : P ∈ A.volume) (hq : Q ∈ A.volume)
    (hs : s ∈ Ioo (0:ℝ) 1) (h : mix3 P Q s ∈ a.polygon) :
    P ∈ a.polygon ∧ Q ∈ a.polygon := by
  obtain ⟨U,hu,rfl⟩ := hp
  obtain ⟨V,hv,rfl⟩ := hq
  obtain ⟨Z,hz,e⟩ := h
  rw [← A.physical_mix] at e
  obtain rfl := A.physical_inj e
  suffices U ∈ a.region ∧ V ∈ a.region from ⟨⟨_,this.1,rfl⟩,⟨_,this.2,rfl⟩⟩
  cases a with
  | front =>
    have b := zero_mix hu.1.1 hv.1.1 hs (show (1-s)*U.2.2+s*V.2.2 = 0 from hz.2)
    exact ⟨⟨hu,b.1⟩,⟨hv,b.2⟩⟩
  | back =>
    have e : (1-s)*U.2.2+s*V.2.2 = 1 := hz.2
    have b := zero_mix (sub_nonneg.mpr hu.1.2) (sub_nonneg.mpr hv.1.2) hs (by linarith)
    exact ⟨⟨hu,(sub_eq_zero.mp b.1).symm⟩,⟨hv,(sub_eq_zero.mp b.2).symm⟩⟩
  | strip k _ =>
    have b := contact_mix hu hv hs rfl k hz.2
    exact ⟨⟨hu,b.1⟩,⟨hv,b.2⟩⟩
end Plate

namespace Joint.Fit.Seam
variable {F : J.Fit A B} (S : F.Seam)

include S in
theorem right_volume (h : OnSide A.K F.parent P.1 P.2.1 P.2.2) :
    A.physical P ∈ B.volume := by
  obtain ⟨u,hu,e⟩ := S.root.covers h
  exact ⟨_,(S.tip.side hu h.1.1).1,((congrArg A.physical e).trans (S.joint u _)).symm⟩

include S in
theorem left_volume (h : OnSide B.K F.child P.1 P.2.1 P.2.2) :
    B.physical P ∈ A.volume := by
  obtain ⟨u,hu,e⟩ := S.tip.covers h
  exact ⟨_,(S.root.side hu h.1.1).1,(S.joint u _).trans (congrArg B.physical e.symm)⟩
end Joint.Fit.Seam

namespace Tree.Physical
variable (G : T.Physical) (h0 : T.Safe 0)
include G h0

theorem cell_chord (hp : P ∈ (T.plate i).volume) (hq : Q ∈ (T.plate i).volume)
    (hs : s ∈ Ioo (0:ℝ) 1) (he : mix3 P Q s ∈ (T.plate j).volume) :
    P ∈ (T.plate j).volume ∧ Q ∈ (T.plate j).volume := by
  by_cases h : i = j
  · subst j; exact ⟨hp,hq⟩
  obtain ⟨U,hu,rfl⟩ := hp
  obtain ⟨V,hv,rfl⟩ := hq
  obtain ⟨Z,hz,eq⟩ := he
  rw [← (T.plate i).physical_mix] at eq
  have hw := mix_in (cell_convex _) hu hv (show s ∈ UnitRange from ⟨hs.1.le,hs.2.le⟩)
  by_cases a : T.edge i j
  · obtain ⟨S⟩ := G.matchSide i j a
    have hh := (T.fit _ _ a).closed hw hz eq.symm
    have b := contact_mix hu hv hs rfl _ hh.1.2
    exact ⟨S.right_volume ⟨hu,b.1⟩,S.right_volume ⟨hv,b.2⟩⟩
  by_cases b : T.edge j i
  · obtain ⟨S⟩ := G.matchSide j i b
    have hh := (T.fit _ _ b).closed hz hw eq
    have c := contact_mix hu hv hs rfl _ hh.2.1.2
    exact ⟨S.left_volume ⟨hu,c.1⟩,S.left_volume ⟨hv,c.2⟩⟩
  exact (T.cells_far h0 ⟨h,a,b⟩ hw hz eq.symm).elim

theorem face_chord {a : (T.plate i).Face} {b : (T.plate j).Face}
    (hp : P ∈ a.polygon) (hq : Q ∈ a.polygon)
    (hs : s ∈ Ioo (0:ℝ) 1) (he : mix3 P Q s ∈ b.polygon) :
    P ∈ b.polygon ∧ Q ∈ b.polygon := by
  obtain ⟨u,v⟩ := G.cell_chord h0 (Plate.Face.volume hp) (Plate.Face.volume hq) hs
    (Plate.Face.volume he)
  exact Plate.Face.chord u v hs he
end Tree.Physical
end SaddleShell.DividerMotion

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Set
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

theorem proper (G : T.Physical) (h0 : T.Safe 0) {d e : X.layout.Face} (h : d ≠ e) :
    ProperFace (X.polygon d) (X.polygon d ∩ X.polygon e) := by
  refine ⟨⟨inter_subset_left,?_⟩,(X.faces G d).1.inter (X.faces G e).1,?_⟩
  · intro bad
    have hs : X.polygon d ⊆ X.polygon e := bad.trans inter_subset_right
    obtain ⟨P,hp,_⟩ := (X.faces G d).2.2.1
    apply X.genuine G h0 h ⟨P,hp,hs hp⟩
    rw [union_eq_self_of_subset_left hs]
    exact (X.faces G e).2.1
  intro P hp Q hq s hs hm
  obtain ⟨a,b⟩ := G.face_chord h0 (a := (X.unpack d).2) (b := (X.unpack e).2)
    hp hq hs hm.2
  exact ⟨⟨hp,a⟩,⟨hq,b⟩⟩

theorem face_to_face (G : T.Physical) (h0 : T.Safe 0) {d e : X.layout.Face} (h : d ≠ e) :
    ProperFace (X.polygon d) (X.polygon d ∩ X.polygon e) ∧
    ProperFace (X.polygon e) (X.polygon d ∩ X.polygon e) :=
  ⟨X.proper G h0 h,by rw [inter_comm]; exact X.proper G h0 h.symm⟩

#print axioms face_to_face
end FreeNet.Distributed.DividerTree.Slabs.Actual
