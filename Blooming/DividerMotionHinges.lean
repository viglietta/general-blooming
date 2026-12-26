import DividerMotionCrease
import DividerMotionCorners

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {ι : Type} {μ t η δ p : ℝ} {A B : Plate μ t} {J : Joint} {R : Blueprint ι}

def level (r : Bool) : ℝ := if r then 1 else 0
theorem level_in (r : Bool) : level r ∈ UnitRange := by cases r <;> simp [UnitRange,level]

namespace Plate
def base (A : Plate μ t) (r : Bool) : A.Face := if r then .back else .front

theorem base_region (A : Plate μ t) (r : Bool) :
    (A.base r).region = {P | P ∈ cell A.K ∧ P.2.2 = level r} := by cases r <;> rfl

def line (A : Plate μ t) (k : A.Edge) (p : ℝ) :=
  A.physical '' {P | OnSide A.K k P.1 P.2.1 P.2.2 ∧ P.2.2 = p}

theorem line_segment (A : Plate μ t) (S : Panel.Sized A.K μ t) (k : A.Edge)
    (hp : p ∈ UnitRange) : Cuts.Segment (A.line k p) := by
  let M := A.model S A.F.corners
  refine ⟨M.mark k 0 p,M.mark k 1 p,fun e => zero_ne_one (M.mark_injective k hp e),?_⟩
  ext Z
  constructor
  · rintro ⟨P,⟨hP,he⟩,rfl⟩
    obtain ⟨u,hu,eq⟩ := M.on_edge k (P := P) hP
    rw [he] at eq
    exact ⟨u,hu,((congrArg M.physical eq).trans (M.mark_linear k u p)).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨M.A.edge k u p,⟨M.A.edge_on M.F k hu hp,rfl⟩,M.mark_linear k u p⟩

theorem strip_line (r : Bool) (k : A.Edge) (h : 0 < (A.K k).shift) :
    (A.base r).polygon ∩ (Face.strip (A := A) k h).polygon = A.line k (level r) := by
  ext Z
  rw [Face.polygon,A.base_region]
  constructor
  · rintro ⟨⟨P,⟨_,he⟩,rfl⟩,⟨Q,hQ,eq⟩⟩
    obtain rfl := A.physical_inj eq
    exact ⟨_,⟨hQ,he⟩,rfl⟩
  · rintro ⟨P,⟨hP,he⟩,rfl⟩
    exact ⟨⟨P,⟨hP.1,he⟩,rfl⟩,⟨P,hP,rfl⟩⟩
end Plate

namespace Joint.Fit.Seam
variable {F : J.Fit A B} (D : F.Seam)

include D in
theorem common (r : Bool) :
    (A.base r).polygon ∩ (B.base r).polygon = A.line F.parent (level r) := by
  ext Z
  rw [Plate.Face.polygon,A.base_region,Plate.Face.polygon,B.base_region]
  constructor
  · rintro ⟨⟨P,⟨hP,he⟩,rfl⟩,⟨Q,⟨hQ,_⟩,eq⟩⟩
    exact ⟨P,⟨(F.closed hP hQ eq.symm).1,he⟩,rfl⟩
  · rintro ⟨P,⟨hP,he⟩,rfl⟩
    refine ⟨⟨P,⟨hP.1,he⟩,rfl⟩,?_⟩
    obtain ⟨u,hu,h⟩ := D.root.covers hP
    rw [he] at h
    exact ⟨D.tip.atP u (level r),⟨(D.tip.side hu (level_in r)).1,rfl⟩,
      ((congrArg A.physical h).trans (D.joint u _)).symm⟩

end Joint.Fit.Seam

namespace Tree
variable {T : Tree ι μ t} {i j : ι}

structure Physical (T : Tree ι μ t) : Prop where
  sized : ∀ i, Panel.Sized (T.plate i).K μ t
  matchSide : ∀ i j, ∀ h : T.edge i j, Nonempty ((T.fit i j h).Seam)

theorem Physical.retained (G : T.Physical) (r : Bool) (e : T.edge i j) :
    Cuts.Segment (((T.plate i).base r).polygon ∩ ((T.plate j).base r).polygon) := by
  obtain ⟨S⟩ := G.matchSide i j e
  rw [S.common r]
  exact (T.plate i).line_segment (G.sized i) _ (level_in r)

theorem Physical.genuine (G : T.Physical) (h0 : T.Safe 0)
    {α : Type*} (f : ∀ i, (T.plate i).Face → α)
    {a : (T.plate i).Face} {b : (T.plate j).Face}
    (hne : f i a ≠ f j b) (hh : (a.polygon ∩ b.polygon).Nonempty) :
    ¬PlanarFace (a.polygon ∪ b.polygon) := by
  by_cases h : i = j
  · subst j
    exact fun hp => hne (congrArg (f i) (Plate.Face.same (G.sized i) hh hp))
  by_cases e : T.edge i j
  · exact (T.fit _ _ e).cross (G.sized i) (G.sized j) _ _
  by_cases e' : T.edge j i
  · rw [union_comm]
    exact (T.fit _ _ e').cross (G.sized j) (G.sized i) _ _
  obtain ⟨_,⟨X,hx,rfl⟩,⟨Y,hy,eq⟩⟩ := hh
  exact (T.cells_far h0 ⟨h,e,e'⟩ (Plate.Face.within hx) (Plate.Face.within hy) eq.symm).elim

end Tree

theorem Blueprint.Good.physical (g : R.Good μ η δ) : g.tree.Physical :=
  ⟨g.sized,fun _ _ h => ⟨g.seam h⟩⟩

#print axioms Tree.Physical.genuine
#print axioms Tree.Physical.retained
#print axioms Blueprint.Good.physical
end SaddleShell.DividerMotion
