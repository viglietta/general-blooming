import SectionBasis
import FiniteDrawing

noncomputable section
namespace SmallLock
open SaddleShell SaddleKin SaddleKin.Frame

structure Base where
  d : ℝ
  e : ℝ
  f : ℝ
  pos : 0 < d
  depth : 0 < f

namespace Base
variable (b : Base)

structure Fits (P Q O : Point) : Prop where
  pq : sqDist Q P = b.d^2
  po : sqDist O P = b.e^2 + b.f^2
  qo : sqDist Q O = (b.d-b.e)^2 + b.f^2

def Good (P Q O : Point) :=
  (sqDist Q P + sqDist O P - sqDist Q O)^2 < 4 * sqDist Q P * sqDist O P

theorem exists_base {P Q O : Point} (h : Good P Q O) : ∃ b : Base, b.Fits P Q O := by
  unfold Good at h
  have q : 0 < sqDist Q P := by
    have n : 0 ≤ sqDist Q P := by unfold sqDist; positivity
    exact lt_of_le_of_ne n (by intro z; rw [← z] at h; nlinarith [sq_nonneg (0 + sqDist O P - sqDist Q O)])
  let d := Real.sqrt (sqDist Q P)
  have dp : 0 < d := Real.sqrt_pos.mpr q
  have ds : d^2 = sqDist Q P := Real.sq_sqrt q.le
  let e := (sqDist Q P + sqDist O P - sqDist Q O) / (2*d)
  have es : 2*d*e = sqDist Q P + sqDist O P - sqDist Q O := mul_div_cancel₀ _ (by positivity)
  have p : 0 < sqDist O P - e^2 := by
    rw [← es, ← ds] at h
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*d^2 by positivity)
    nlinarith
  exact ⟨⟨d,e,_,dp,Real.sqrt_pos.mpr p⟩,ds.symm,by dsimp; rw [Real.sq_sqrt p.le]; ring,
    by dsimp; rw [Real.sq_sqrt p.le]; nlinarith⟩

def axis (P Q : Point) := sm b.d⁻¹ (sub (xyz Q) (xyz P))
def second (P Q O : Point) := sm b.f⁻¹ (sub (sub (xyz O) (xyz P)) (sm b.e (b.axis P Q)))

variable {b} {P Q O : Point}

theorem Fits.axes (g : b.Fits P Q O) :
    SaddleKin.sq (b.axis P Q) = 1 ∧ SaddleKin.sq (b.second P Q O) = 1 ∧ dot (b.axis P Q) (b.second P Q O) = 0 := by
  let u := sub (xyz Q) (xyz P)
  let v := sub (xyz O) (xyz P)
  have hu : SaddleKin.sq u = b.d^2 := by simpa [u,SaddleKin.sq,dot,sub,xyz,sqDist,pow_two] using g.pq
  have hv : SaddleKin.sq v = b.e^2 + b.f^2 := by simpa [v,SaddleKin.sq,dot,sub,xyz,sqDist,pow_two] using g.po
  have h : dot u v = b.d*b.e := by
    have pol : 2 * dot u v = sqDist Q P + sqDist O P - sqDist Q O := by
      simp only [u,v,dot,sub,xyz,sqDist]; ring
    rw [g.pq,g.po,g.qo] at pol
    linarith
  have mul (x y : V) (c : ℝ) : dot (sm c x) y = c * dot x y := by simp [dot,sm]; ring
  have scl (x : V) (c : ℝ) : SaddleKin.sq (sm c x) = c^2 * SaddleKin.sq x := by simp [SaddleKin.sq,dot,sm]; ring
  have ax : SaddleKin.sq (b.axis P Q) = 1 := by
    change SaddleKin.sq (sm b.d⁻¹ u) = _
    rw [scl,hu,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 b.pos.ne')]
  have dy : dot (b.axis P Q) v = b.e := by
    change dot (sm b.d⁻¹ u) v = _
    rw [mul,h,inv_mul_cancel_left₀ b.pos.ne']
  have diff (x y : V) (c : ℝ) : SaddleKin.sq (sub x (sm c y)) = SaddleKin.sq x + c^2 * SaddleKin.sq y - 2*c*dot y x := by
    simp only [SaddleKin.sq,dot,sub,sm]; ring
  have dl (x y : V) (c : ℝ) : dot y (sub x (sm c y)) = dot y x - c * SaddleKin.sq y := by
    simp only [SaddleKin.sq,dot,sub,sm]; ring
  refine ⟨ax,?_,?_⟩
  · change SaddleKin.sq (sm b.f⁻¹ (sub v (sm b.e (b.axis P Q)))) = _
    rw [scl,diff,hv,ax,dy, show b.e^2 + b.f^2 + b.e^2 * 1 - 2*b.e*b.e = b.f^2 by ring,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 b.depth.ne')]
  · change dot _ (sm b.f⁻¹ (sub v (sm b.e (b.axis P Q)))) = _
    rw [Frame.flip,mul,Frame.flip,dl,dy,ax]; ring

def Fits.frame (g : b.Fits P Q O) : SaddleKin.Frame :=
  ⟨xyz P,b.axis P Q,b.second P Q O,g.axes.1,g.axes.2.1,g.axes.2.2⟩

theorem Fits.images (g : b.Fits P Q O) :
    g.frame.basis P = (0,0,0) ∧ g.frame.basis Q = (0,b.d,0) ∧ g.frame.basis O = (0,b.e,b.f) := by
  have f := b.depth.ne'
  have d := b.pos.ne'
  constructor
  · apply g.frame.basis.symm.injective
    rw [Homeomorph.symm_apply_apply]
    change P = coords (g.frame.globalize _)
    simp [globalize,coords,add,sm,frame,xyz]
  constructor
  · apply g.frame.basis.symm.injective
    rw [Homeomorph.symm_apply_apply]
    change Q = coords (g.frame.globalize _)
    simp [globalize,coords,add,sm,frame,axis,xyz,sub]
    field_simp
    ring
  apply g.frame.basis.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change O = coords (g.frame.globalize _)
  simp [globalize,coords,add,sm,frame,second,xyz,sub]
  field_simp
  ring

end Base
end SmallLock
