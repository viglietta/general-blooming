import PolygonOrthoSign

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet SaddleKin
open SaddleShell (sqDist sectionAt inLeaf mix3)

variable {E V : Type} [Fintype E] [Fintype V]

def trans (i : Pin E V) (p : Pt) := (axisFrame i).basis ((base E V).place.f p)

theorem trans_dist (i : Pin E V) (p q : Pt) :
    sqDist (trans i p) (trans i q) = sqDist p q := by
  rw [trans,trans,Frame.rigid,SaddleShell.Placement.rigid]

theorem trans_height (i : Pin E V) (p : Pt) : (trans i p).2.1 = p.2.2 := by
  rw [trans,← shared_level]
  change ((landing E V).basis ((landing E V).basis.symm (swap p))).2.1 = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem trans_first (i : Pin E V) (p : Pt) :
    (trans i p).1 = (trans i (p.1,p.2.1,0)).1 := by
  have h := trans_dist i p (p.1,p.2.1,0)
  simp only [sqDist,trans_height,sub_zero,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_add] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ((trans i p).2.2-(trans i (p.1,p.2.1,0)).2.2)]))

def axisIso (i : Pin E V) : Iso where
  f p := ((trans i (p.1,p.2,0)).1,(trans i (p.1,p.2,0)).2.2)
  affine p q u := by
    have e : trans i ((mix p q u).1,(mix p q u).2,0) =
        mix3 (trans i (p.1,p.2,0)) (trans i (q.1,q.2,0)) u := by
      rw [show ((mix p q u).1,(mix p q u).2,(0:ℝ)) =
        mix3 (p.1,p.2,0) (q.1,q.2,0) u by simp [mix,mix3]]
      unfold trans
      rw [SaddleShell.Placement.affine,basis_mix]
    rw [e]
    rfl
  metric p q := by
    have e := trans_dist i (p.1,p.2,0) (q.1,q.2,0)
    simp only [sqDist,trans_height,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at e
    exact e

theorem axisIso_read (i : Pin E V) (p : Point) :
    ((axisIso i).f ((base E V).chart.f p)).1 =
      ((axisFrame i).basis (coords (Root.lift E V p))).1 := by
  change (trans i ((base E V).front p)).1 = _
  rw [trans,Slice.place_front]
  rfl

def proj (i : Pin E V) (p : Pt) := (((axisFrame i).basis p).1,((axisFrame i).basis p).2.1)

theorem rootBasis (i : Pin E V) (s : (basePoly E V).Vertex → ℝ) (p : Pt) :
    proj i ((base E V).place.f p) = sectionAt
      ((basePoly E V).namedSide (baseStart none) s (baseIndex (some i))) p := by
  let l : Root.Label E V := some i
  have normal := (axisIso i).normal (Root.poly E V) (Root.first l) (base E V).chart
    (by rw [axisIso_read,Root.first_val]; exact axis_zero i 0)
    (by rw [axisIso_read,Root.second_val]; exact axis_zero i 1)
    (fun z hz => (axisIso_read i z).symm ▸ root_positive i hz) s (p.1,p.2.1)
  unfold sectionAt Outline.namedSide baseIndex
  rw [Equiv.apply_symm_apply]
  exact Prod.ext ((trans_first i p).trans normal.symm) (trans_height i p)

variable (G : Network E V) (j₀ : V) (i : Pin E V)
variable (P : Outline (onLeaf G j₀ i))

theorem end_zero (b : Bool) :
    ((leaf i).chart.f (ends (Root.center i) (Root.leafLine i) b)).1 = 0 := by
  have eq : ∃ u, ends (Root.center i) (Root.leafLine i) b = seam i u := by
    let u := Root.leafParam i (if b then 0 else 1)
    have e : (if b then Root.center i+1/2 else Root.center i-1/2) = Root.along i u := by
      unfold u Root.leafParam Root.along
      cases side i <;> cases b <;> simp <;> ring
    refine ⟨u,?_⟩
    unfold ends Line.graph seam
    rw [e,one_mul,Root.pin_height]
  obtain ⟨u,hu⟩ := eq
  rw [hu,seam_zero]

theorem blade_slack (s : (bladePoly G j₀ i P).Vertex → ℝ) (p : Point) :
    ((bladePoly G j₀ i P).namedSide (leafStart G j₀ i P) s 0).slack p.1 p.2 0 = -p.1 := by
  have h := (Root.leaf_ends G j₀ i P).choose_spec
  rw [Outline.namedSide,Outline.labels_zero]
  exact Iso.reflected.normal P (Root.blade G j₀ i P) (leaf i).chart
    (by unfold Root.blade; rw [h.1]; exact neg_eq_zero.mpr (end_zero i true))
    (by unfold Root.blade; rw [h.2]; exact neg_eq_zero.mpr (end_zero i false))
    (fun _ hz => neg_nonneg.mpr (flat_negative hz)) s p

theorem leafBasis (s : (bladePoly G j₀ i P).Vertex → ℝ) (θ : ℝ) (p : Pt) :
    proj i ((setAngle i θ).f p) = inLeaf θ
      (sectionAt ((bladePoly G j₀ i P).namedSide (leafStart G j₀ i P) s 0) p).1 p.2.2 := by
  unfold proj sectionAt
  rw [read_angle]
  have e := blade_slack G j₀ i P s (p.1,p.2.1)
  simp only [e]

#print axioms SaddlePolygon.Ortho.rootBasis
#print axioms SaddlePolygon.Ortho.leafBasis

end SaddlePolygon.Ortho
