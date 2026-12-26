import StripTopologyCover
import ShellCreaseBasis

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
open SaddleMount.EffectivePlane (Plane lift residual det cross inner meet lift_dot offset)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot dot_comm)
open Real
namespace Seam

theorem cross_cycle (x y z : Vec) : dot (cross x y) z = dot (cross y z) x := by
  simp [cross,dot]
  ring

theorem cross_perp (x y : Vec) : dot (cross x y) x = 0 := by
  simp [cross,dot]
  ring

theorem cross_perp' (x y : Vec) : dot (cross x y) y = 0 := by
  simp [cross,dot]
  ring

theorem regular_triple {a b c : Vec} (h : dot a a = 1)
    (u : ∀ w : Vec, dot w a = 0 → dot w b = 0 → dot w c = 0 → w = 0) :
    dot a (cross b c) ≠ 0 := by
  intro z
  rw [dot_comm] at z
  have f := u (cross a b) (cross_perp _ _) (cross_perp' _ _) ((cross_cycle _ _ _).trans z)
  have g := u (cross c a) (cross_perp' _ _) ((cross_cycle _ _ _).trans
    ((cross_cycle _ _ _).trans z)) (cross_perp _ _)
  have v (y : Vec) : cross a y = 0 := by
    refine u _ (cross_perp _ _) ?_ ?_
    · rw [cross_cycle,cross_cycle]
      have ab : cross b a = -cross a b := by ext <;> simp [cross] <;> ring
      rw [ab,f];simp [dot]
    rw [cross_cycle,cross_cycle,g];simp [dot]
  have q := v (1,0,0)
  have t := v (0,1,0)
  simp [cross] at q t
  simp [dot,q.1,q.2,t.2] at h

theorem unique_meet {a b c : Plane} {X : Point} (h : dot a.1 a.1 = 1)
    (e : residual a X = 0) (f : residual b X = 0) (g : residual c X = 0)
    (u : ∀ Y, residual a Y = 0 → residual b Y = 0 → residual c Y = 0 → Y = X) :
    det a b c ≠ 0 ∧ lift (meet a b c) = X := by
  have z : det a b c ≠ 0 := by
    apply regular_triple h
    intro w i j l
    have add (p : Plane) (r : residual p X = 0) (d : dot w p.1 = 0) :
        residual p (X+lift w) = 0 := by
      have t : residual p (X+lift w) = residual p X + SaddleMount.EffectivePlane.inner (lift w) (lift p.1) := by
        simp [SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.inner];ring
      rw [t,r,lift_dot,d];norm_num
    have a₁ := u (X+lift w) (add a e i) (add b f j) (add c g l)
    have a₂ : lift w = 0 := add_left_cancel (a₁.trans (add_zero X).symm)
    simpa [lift,Prod.ext_iff] using a₂
  obtain ⟨i,j,l⟩ := SaddleMount.EffectivePlane.incidence z
  refine ⟨z,u _ ?_ ?_ ?_⟩
  · rw [SaddleMount.EffectivePlane.residual,lift_dot,i,sub_self]
  · rw [SaddleMount.EffectivePlane.residual,lift_dot,j,sub_self]
  rw [SaddleMount.EffectivePlane.residual,lift_dot,l,sub_self]

theorem reflected {A B : Original} {K : Joint} (F : A.Pair B K)
    {x y : Point} (h : A.frame.f x = B.frame.f y) :
    y.2.2 = sin K.start * (A.side F.i).slack x.1 x.2.1 0 - cos K.start * x.2.2 ∧
    x.2.2 = sin K.start * (B.side F.j).slack y.1 y.2.1 0 - cos K.start * y.2.2 := by
  have p := (F.left x).symm.trans ((congrArg (fun z => xy (K.frame z)) h).trans (F.right y))
  constructor
  · change _ = sin K.start * (sectionAt (A.side F.i) x).1 - cos K.start * (sectionAt (A.side F.i) x).2
    rw [p]
    simp only [inLeaf]
    linear_combination -y.2.2 * sin_sq_add_cos_sq K.start
  have r := congrArg Prod.snd p
  simp only [sectionAt,inLeaf] at r
  linarith only [r]

theorem on_parent {A B : Original} {K : Joint} (F : A.Pair B K)
    {a : Plane} (q : B.frame.f = world a) (u : dot a.1 a.1 = 1) (x : Point) :
    residual a (A.frame.f x) = cos K.start * x.2.2 -
      sin K.start * (A.side F.i).slack x.1 x.2.1 0 := by
  obtain ⟨y,h⟩ := B.frame.onto (A.frame.f x)
  have r := (reflected F h.symm).1
  rw [←h,q,world_front u,r]
  ring

theorem on_child {A B : Original} {K : Joint} (F : A.Pair B K)
    {a : Plane} (q : A.frame.f = world a) (u : dot a.1 a.1 = 1) (x : Point) :
    residual a (B.frame.f x) = cos K.start * x.2.2 -
      sin K.start * (B.side F.j).slack x.1 x.2.1 0 := by
  obtain ⟨y,h⟩ := A.frame.onto (B.frame.f x)
  have r := (reflected F h).2
  rw [←h,q,world_front u,r]
  ring

theorem residual_offset (a : Plane) (x : Point) (z : ℚ) :
    residual (offset a z) x = residual a x - z := by
  simp only [SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.offset,Rat.cast_add]
  ring

theorem hinge_eq {φ x z t : ℝ} (h : Initial φ) :
    cos φ * (z*t) - sin φ * x - -(z*t) = 0 ↔
      x + z * -inset φ t t = 0 := by
  have e : cos φ * (z*t) - sin φ * x - -(z*t) = -(x+z * -inset φ t t) * sin φ := by
    rw [inset]
    field_simp [h.sine.ne']
    ring
  rw [e,mul_eq_zero,or_iff_left h.sine.ne',neg_eq_zero]

theorem hinge_plane {ι : Type} {B : Blueprint ι} {i j : ι} {e : (B.panel i).Edge}
    {a : Plane} {μ : ℝ} {r : ℚ} (h : B.hinge i e = some j)
    (s : ∀ x : Point, residual a ((B.panel i).frame.f x) = cos (B.joint j).start * x.2.2 -
      sin (B.joint j).start * ((B.panel i).side e).slack x.1 x.2.1 0)
    (dp : depth μ = (r:ℝ)) (p : SaddlePolygon.Point) (z : ℚ) :
    (B.K μ i e).slack p.1 p.2 z = 0 ↔ residual (offset a (-(z*r)))
      ((B.panel i).frame.f (placed (depth μ) (p.1,p.2,z))) = 0 := by
  rw [residual_offset,s,shifted_slack,Blueprint.value,h,dp,Rat.cast_neg,Rat.cast_mul]
  exact (hinge_eq (B.joint j).initial).symm

theorem corner_point {a b c : Plane} {μ : ℝ} {r z : ℚ} {F : Placement}
    {L M : SaddleShell.Side} {x y : ℝ} (h : L.det M ≠ 0)
    (fx : L.slack x y z = 0) (fy : M.slack x y z = 0)
    (w : F.f = world a) (u : dot a.1 a.1 = 1) (dp : depth μ = (r:ℝ))
    (l : ∀ p : SaddlePolygon.Point, L.slack p.1 p.2 z = 0 ↔
      residual b (F.f (placed (depth μ) (p.1,p.2,z))) = 0)
    (m : ∀ p : SaddlePolygon.Point, M.slack p.1 p.2 z = 0 ↔
      residual c (F.f (placed (depth μ) (p.1,p.2,z))) = 0) :
    det (offset a (-(z*r))) b c ≠ 0 ∧
      lift (meet (offset a (-(z*r))) b c) = F.f (placed (depth μ) (x,y,z)) := by
  have a₀ (v : Point) :
      residual (offset a (-(z*r))) (F.f v) = 0 ↔ v.2.2 = (z:ℝ) * depth μ := by
    rw [w,residual_offset,world_front u,Rat.cast_neg,Rat.cast_mul,dp,sub_eq_zero,neg_inj]
  refine unique_meet u ((a₀ _).mpr rfl) ((l (x,y)).mp fx) ((m (x,y)).mp fy) ?_
  intro Y p q s
  obtain ⟨⟨i,j,t⟩,rfl⟩ := F.onto Y
  have b₀ : t = (z:ℝ) * depth μ := (a₀ _).mp p
  subst t
  have p₁ := (l (i,j)).mpr q
  have p₂ := (m (i,j)).mpr s
  obtain ⟨w₁,w₂⟩ := Side.unique h (p₁.trans fx.symm) (p₂.trans fy.symm)
  change i = x at w₁
  change j = y at w₂
  subst i j
  rfl

#print axioms corner_point
#print axioms hinge_plane
#print axioms unique_meet
#print axioms on_parent
end Seam
end PairedInteger.Strip.Topology
end
