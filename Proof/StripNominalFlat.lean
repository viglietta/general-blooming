import StripNominalTurn

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddlePolygon.Boundary (turn)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

def affineFace (f : SaddlePolygon.Point → R) (a : SaddlePolygon.Point) :=
  f (0,0) + a.1 • (f (1,0)-f (0,0)) + a.2 • (f (0,1)-f (0,0))

theorem world_affine (A : DividerSpine.Sheet) (a : SaddlePolygon.Point) :
    A.world a = affineFace A.world a := by
  have h := A.world_mix (SaddlePolygon.Ortho.mix (0,0) (1,0) (2*a.1))
    (SaddlePolygon.Ortho.mix (0,0) (0,1) (2*a.2)) (1/2)
  have e : SaddlePolygon.Ortho.mix (SaddlePolygon.Ortho.mix (0,0) (1,0) (2*a.1))
      (SaddlePolygon.Ortho.mix (0,0) (0,1) (2*a.2)) (1/2) = a := by
    ext <;> simp [SaddlePolygon.Ortho.mix] <;> ring
  rw [e] at h
  rw [h,A.world_mix,A.world_mix]
  ext <;> simp [SaddleShell.mix3,affineFace] <;> ring

theorem world_diff (A : DividerSpine.Sheet) (a b : SaddlePolygon.Point) :
    A.world a - A.world b =
      (a.1-b.1) • (A.world (1,0)-A.world (0,0)) +
      (a.2-b.2) • (A.world (0,1)-A.world (0,0)) := by
  rw [world_affine A a,world_affine A b,affineFace,affineFace,sub_smul,sub_smul]
  abel

def wedge (a b : R) : R :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

theorem wedge_span (u v : R) (a b c d : ℝ) :
    wedge (a • u + b • v) (c • u + d • v) = (a*d-b*c) • wedge u v := by
  ext <;> simp [wedge] <;> ring

theorem triple_flat (A : DividerSpine.Sheet) (p q x y : SaddlePolygon.Point) :
    inner (A.world y - A.world p) (wedge (A.world q - A.world p) (A.world x - A.world p)) = 0 := by
  rw [world_diff A y p,world_diff A q p,world_diff A x p,wedge_span]
  have h (u v : R) (a b c : ℝ) :
      inner (a • u + b • v) (c • wedge u v) = 0 := by simp [inner,wedge];ring
  exact h _ _ _ _ _

theorem triple_read (A : DividerSpine.Sheet) (p q x y : SaddlePolygon.Point)
    {P Q X Y : Vec} (p' : lift P = A.world p) (q' : lift Q = A.world q)
    (x' : lift X = A.world x) (y' : lift Y = A.world y) :
    dot (Y-P) (cross (Q-P) (X-P)) = 0 := by
  have h := triple_flat A p q x y
  rw [←p',←q',←x',←y'] at h
  have e : (dot (Y-P) (cross (Q-P) (X-P)):ℝ) = 0 := by
    rw [← lift_dot]
    simpa only [inner,cross,lift,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub,Rat.cast_mul,wedge] using h
  exact_mod_cast e

variable {m : ℕ} (J : SingleCut.Instance m)

theorem nominal_flat (t : Tile J) (i j k l : ℕ) :
    let v := label J t
    dot (v l-v i) (cross (v j-v i) (v k-v i)) = 0 := by
  let A := (build J).sheet (explicit_scale J) (initial J) t
  let x := (view J t).atNum
  have f (s : ℕ) : lift (label J t s) = A.world (x s) :=
    (label_spec J t s).trans ((build J).world_eq (explicit_scale J) (initial J) t (x s)).symm
  exact triple_read A _ _ _ _ (f i) (f j) (f k) (f l)

#print axioms nominal_flat
end PairedInteger.Strip
end
