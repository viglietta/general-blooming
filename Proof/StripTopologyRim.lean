import StripTopologySeam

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
open SaddleShell
open SaddleMount.EffectivePlane (Plane lift residual)
open SaddleMount.Strip (world chart chart_inner chart_z chart_x chart_y U W side side_boundary value)
open SaddleMount.ExplicitNormal (dot dot_comm)
open SaddlePolygon.Ortho (Iso)
namespace Seam

def sideIso (L : SaddleShell.Side) : Iso where
  f u := (L.slack u.1 u.2 0,-L.b*u.1+L.a*u.2)
  affine x y t := by
    apply Prod.ext <;> simp only [SaddlePolygon.Ortho.mix,SaddleShell.Side.slack] <;> ring
  metric p q := by
    simp only [SaddlePolygon.Ortho.d2,SaddleShell.Side.slack]
    linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*L.unit

structure Exact (P : Original) (e : P.Edge) (L : SaddleShell.Side) : Prop where
  start : L.slack (endpoint P e false).1 (endpoint P e false).2 0 = 0
  finish : L.slack (endpoint P e true).1 (endpoint P e true).2 0 = 0
  inside : ∀ v : P.polygon.Vertex, 0 ≤ L.slack v.val.1 v.val.2 0

theorem Exact.unique {P : Original} {e : P.Edge} {L : SaddleShell.Side} (h : Exact P e L)
    (x y : ℝ) : (P.side e).slack x y 0 = L.slack x y 0 := by
  have p : Convex ℝ {v : SaddlePolygon.Point | 0 ≤ L.slack v.1 v.2 0} := by
    intro a ha b hb s t hs ht g
    change 0 ≤ ((sideIso L).f a).1 at ha
    change 0 ≤ ((sideIso L).f b).1 at hb
    change 0 ≤ ((sideIso L).f (s • a + t • b)).1
    rw [show s = 1-t by linarith only [g]]
    change 0 ≤ ((sideIso L).f (SaddlePolygon.Ortho.mix a b t)).1
    rw [(sideIso L).affine]
    exact add_nonneg (mul_nonneg (by linarith only [g,hs]) ha) (mul_nonneg ht hb)
  have a : ∀ z ∈ P.region, 0 ≤ ((sideIso L).f z).1 := by
    intro z hz
    rw [←P.polygon.hull] at hz
    exact convexHull_min (fun u h' => h.inside ⟨u,h'⟩) p hz
  apply (sideIso L).signed P.polygon (P.polygon.labels P.start e) h.start _ a 0 (x,y)
  rw [←P.polygon.labels_next]
  exact h.finish

theorem world_point {a : Plane} (ha : dot a.1 a.1 = 1) (v : Vec) {t : ℝ}
    (e : (value v a:ℝ) = -t) :
    world a ((SaddleMount.Strip.chart a v).1,(SaddleMount.Strip.chart a v).2.1,t) = lift v := by
  have r : (a.2:ℝ)-t = ((SaddleMount.Strip.chart a v).2.2:ℝ) := by
    rw [←chart_z ha,dot_comm]
    unfold value at e
    push_cast at e
    linarith only [e]
  have u (n : Vec) :
      SaddleMount.EffectivePlane.inner (world a ((SaddleMount.Strip.chart a v).1,(SaddleMount.Strip.chart a v).2.1,t)) (lift n) =
      SaddleMount.EffectivePlane.inner (lift v) (lift n) := by
    rw [SaddleMount.Strip.world_inner,chart_x,chart_y,chart_z ha,
      SaddleMount.EffectivePlane.lift_dot,←chart_inner a v n]
    simp only [dot,Rat.cast_add,Rat.cast_mul,r]
  have z := u (1,0,0)
  have w := u (0,1,0)
  have y := u (0,0,1)
  simp only [SaddleMount.EffectivePlane.inner,lift,Rat.cast_one,Rat.cast_zero,
    mul_zero,mul_one,zero_add,add_zero] at z w y
  exact Prod.ext z (Prod.ext w y)

theorem residual_point (a : Plane) (v : Vec) : residual a (lift v) = (value v a:ℝ) := by
  rw [SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.lift_dot,value,Rat.cast_sub]

theorem joint_depth {A B : Original} {K : Joint} (F : A.Pair B K)
    {p q : SaddlePolygon.Point} {t : ℝ} (h : A.frame.f (place p t) = B.frame.f (place q t)) :
    (A.side F.i).slack p.1 p.2 0 = inset K.start t t ∧
    (B.side F.j).slack q.1 q.2 0 = inset K.start t t := by
  have g := (F.left (place p t)).symm.trans ((congrArg (fun x => xy (K.frame x)) h).trans
    (F.right (place q t)))
  have k := K.initial.miter t
  change ((A.side F.i).slack p.1 p.2 0,t) =
    inLeaf K.start ((B.side F.j).slack q.1 q.2 0) t at g
  have b : (B.side F.j).slack q.1 q.2 0 = inset K.start t t := by
    apply mul_right_cancel₀ K.initial.sine.ne'
    have v := congrArg Prod.snd g
    have w := congrArg Prod.snd k
    simp only [inLeaf] at v w
    linarith only [v,w]
  rw [b,k] at g
  exact ⟨congrArg Prod.fst g,b⟩

#print axioms Exact.unique
#print axioms world_point
#print axioms joint_depth
end Seam
end PairedInteger.Strip.Topology
end
