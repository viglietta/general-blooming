import StripTopologyGap
import StripPositiveClear

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set SaddleShell SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (lift)
open SaddleKin (add sm)
variable {ε : ℝ}

def close (ε : ℝ) (P Q : Point) := sep (SaddleKin.point P) (SaddleKin.point Q) ≤ ε

theorem close_mix {P Q U V : Point} {t : ℝ} (a : close ε P U) (b : close ε Q V)
    (ht : t ∈ UnitRange) : close ε (mix3 P Q t) (mix3 U V t) := by
  have f (z : ℝ) (hz : 0 ≤ z) (p q : SaddleKin.V) :
      sep (sm z p) (sm z q) ≤ z * sep p q := by
    simpa only [sub_self,abs_zero,zero_mul,add_zero,abs_of_nonneg hz] using scaled z z p q
  have i := sub_nonneg.mpr ht.2
  have j := ht.1
  exact (plus (sm (1-t) (SaddleKin.point P)) (sm (1-t) (SaddleKin.point U))
    (sm t (SaddleKin.point Q)) (sm t (SaddleKin.point V))).trans
      ((add_le_add ((f _ i _ _).trans (mul_le_mul_of_nonneg_left a i))
        ((f _ j _ _).trans (mul_le_mul_of_nonneg_left b j))).trans_eq (by ring))

theorem trace_mix {i : Tile J} {P Q : Point} {t : ℝ}
    (a : Traced (build J) (explicit_scale J) ε i P)
    (b : Traced (build J) (explicit_scale J) ε i Q)
    (ht : t ∈ UnitRange) : Traced (build J) (explicit_scale J) ε i (mix3 P Q t) := by
  obtain ⟨x,hx,f⟩ := a
  obtain ⟨y,hy,g⟩ := b
  let Z := build J
  let S := explicit_scale J
  let W := Z.sheet S (initial J) i
  have cv : Convex ℝ W.region := W.outline.hull ▸ convex_convexHull ℝ _
  have xi : x ∈ W.region := by rw [show W.region = _ from Z.region_eq S (initial J) i]; exact hx
  have yi : y ∈ W.region := by rw [show W.region = _ from Z.region_eq S (initial J) i]; exact hy
  refine ⟨SaddlePolygon.Ortho.mix x y t,?_,?_⟩
  · rw [←Scheme.region_eq _ _ (initial J)]
    exact cv xi yi (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  change close ε _ (Z.spatial S (initial J) i _)
  rw [←Z.world_eq,DividerSpine.Sheet.world_mix,Z.world_eq,Z.world_eq]
  exact close_mix f g ht

theorem trace_label (i : Tile J) (k : ℕ) {P : Point}
    (h : close ε P (lift (label J i k))) : Traced (build J) (explicit_scale J) ε i P := by
  rw [label_spec] at h
  refine ⟨(view J i).atNum k,?_,h⟩
  rw [←Scheme.region_eq _ _ (initial J)]
  exact (view J i).P.mem ((view J i).P.labels (view J i).i ((view J i).select k))

theorem trace_front {i : Tile J} (A : Original)
    (h : ∀ k, Traced (build J) (explicit_scale J) ε i (A.corner k false))
    (P : Point) (p : P ∈ A.front) : Traced (build J) (explicit_scale J) ε i P := by
  let f := fun x : SaddlePolygon.Point => A.frame.f (x.1,x.2,0)
  have e (x y : SaddlePolygon.Point) (t : ℝ) :
      f (SaddlePolygon.Ortho.mix x y t) = mix3 (f x) (f y) t := by
    unfold f
    rw [←A.frame.affine]
    simp only [mix3,SaddlePolygon.Ortho.mix,mul_zero,add_zero]
  have v (x : A.polygon.Vertex) : Traced (build J) (explicit_scale J) ε i (f x.val) := by
    obtain ⟨j,rfl⟩ := (A.polygon.labels A.start).surjective x
    exact h j
  obtain ⟨x,hx,rfl⟩ := p
  obtain ⟨a,b,c,u,hu,t,ht,rfl⟩ := ShellScale.Local.fan A.polygon hx
  change Traced _ _ _ _ (f _)
  rw [e,e]
  exact trace_mix (v a) (trace_mix (v b) (v c) ht) hu

namespace Assembly
variable (A : Assembly J)

def cornersNear (ε : ℝ) : Prop := ∀ i k, ∃ j, close ε ((A.surface i).corner k false) (lift (label J i j))

theorem traced (h : A.cornersNear ε) (i : Tile J) (P : Point) (hp : P ∈ (A.surface i).front) :
    Traced (build J) (explicit_scale J) ε i P := by
  apply trace_front _ _ P hp
  intro k
  obtain ⟨j,u⟩ := h i k
  exact trace_label i j u

#print axioms traced
end Assembly
end PairedInteger.Strip.Topology
end
