import GateTriScore

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Spine
open TriangleTree.Blade.Joint (starts)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open Set FiniteDrawing
open FanSample.Deck (vertices)
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem ip_blend (N : Point) : Blend (ip N) := by
  intro x y a b _
  simp only [ip,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem plane {f : Face} (d : 0 < Spine.size f) :
    PlanarFace (convexHull ℝ (vertices f)) := by
  let N := wedge (edge f) (radial f)
  let U : Placement := ⟨id,continuous_id,fun _ _ => rfl,fun _ _ _ => rfl⟩
  have pin : convexHull ℝ (vertices f) ⊆ {x | ip N x = ip N f.hi} := by
    refine convexHull_min ?_ ?_
    · rintro _ (rfl|rfl|rfl)
      · change ip N f.apex = _
        simp only [N,wedge,ip,edge,radial,Prod.fst_sub,Prod.snd_sub]
        ring
      · change ip N f.lo = _
        simp only [N,wedge,ip,edge,radial,Prod.fst_sub,Prod.snd_sub]
        ring
      exact rfl
    intro x hx y hy a b _ _ e
    change ip N x = ip N f.hi at hx
    change ip N y = ip N f.hi at hy
    change ip N _ = ip N f.hi
    rw [ip_blend N x y _ _ e,hx,hy,←add_mul,e,one_mul]
  have h : 0 < N.1^2 + N.2.1^2 + N.2.2^2 := by
    simp only [pow_two]
    exact d
  exact U.bisector (d:=ip N f.hi) h f.hi rfl (fun z hz => ⟨z,rfl,pin hz⟩)

theorem spans {f : Face} (d : 0 < Spine.size f) :
    HasTriangle (convexHull ℝ (vertices f)) := by
  have a := subset_convexHull ℝ (vertices f)
  have g : f.hi ≠ f.lo := by
    intro z
    have t := edge_pos d
    simp [edge,z,Spine.sq,ip] at t
  refine ⟨f.hi,a (.inr (.inr rfl)),f.lo,a (.inr (.inl rfl)),f.apex,a (.inl rfl),g,?_⟩
  intro r e
  obtain ⟨x,y,z⟩ := weights f 1 0 0
  have k := blend_read f 1 0 0 f.hi f.lo (1-r) r (by ring)
  change read f 1 0 0 (mix3 f.hi f.lo r) = _ at k
  rw [←e,x,y,z] at k
  simp [d.ne'] at k

#print axioms plane
#print axioms spans
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
