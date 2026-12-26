import DividerReadAxis
import DividerMotionBlueprint
import Tripod

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 700000

variable {U : Type} [TopologicalSpace U]
structure Trace (A : Original) (U : Type) [TopologicalSpace U] where
  f : U → Point → Point
  rigid : ∀ t, ∀ p ∈ A.front, ∀ q ∈ A.front, sqDist (f t p) (f t q) = sqDist p q
  cont : ∀ p ∈ A.front, Continuous fun t => f t p

structure Sample (A : Original) where
  x : ℝ
  y : ℝ
  d : ℝ
  pos : 0 < d
  o : (x,y) ∈ A.region
  a : (x+d,y) ∈ A.region
  b : (x,y+d) ∈ A.region

theorem sample (A : Original) : Nonempty (Sample A) := by
  obtain ⟨⟨x,y⟩,h⟩ := A.polygon.full
  obtain ⟨d,p,g⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨⟨x,y,d/2,half_pos p,interior_subset h,g ?_,g ?_⟩⟩ <;>
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,add_sub_cancel_left,
      sub_self,abs_zero,abs_of_pos (half_pos p)] <;> constructor <;> linarith

namespace Trace
variable {A : Original} (M : Trace A U) (K : Sample A)
def image (t : U) (x y : ℝ) := M.f t (A.frame.f (x,y,0))

theorem metric (t : U) {x y v w} (p : (x,y) ∈ A.region) (q : (v,w) ∈ A.region) :
    sqDist (M.image t x y) (M.image t v w) = (x-v)^2+(y-w)^2 := by
  rw [image,image,M.rigid t _ ⟨_,p,rfl⟩ _ ⟨_,q,rfl⟩,A.frame.rigid]
  simp [sqDist]

def survey (t : U) : Tripod where
  o := M.image t K.x K.y
  y := M.image t (K.x+K.d) K.y
  z := M.image t K.x (K.y+K.d)
  d := K.d
  pos := K.pos
  oy := by rw [M.metric t K.o K.a]; ring
  oz := by rw [M.metric t K.o K.b]; ring
  yz := by rw [M.metric t K.a K.b]; ring

theorem read (t : U) {x y} (h : (x,y) ∈ A.region) :
    (M.survey K t).frame.basis (M.image t x y) = (0,x-K.x,y-K.y) := by
  apply (M.survey K t).identifies
  all_goals dsimp only [survey]
  · rw [M.metric t K.o h]; ring
  · rw [M.metric t K.a h]; ring
  · rw [M.metric t K.b h]; ring

open SaddleKin.Frame in
theorem varying {p : U → Point} (hp : Continuous p) :
    Continuous (fun t => (M.survey K t).frame.basis (p t)) ∧
    Continuous (fun t => (M.survey K t).frame.basis.symm (p t)) := by
  have a := M.cont _ ⟨_,K.o,rfl⟩
  have b := M.cont _ ⟨_,K.a,rfl⟩
  have c := M.cont _ ⟨_,K.b,rfl⟩
  dsimp only at a b c
  constructor
  · change Continuous (fun t => (M.survey K t).frame.localize (xyz (p t)))
    simp only [localize,x,Tripod.frame,survey,image,Tripod.step,xyz,cross,dot,sm,sub]
    fun_prop
  · change Continuous (fun t => coords ((M.survey K t).frame.globalize (p t)))
    simp only [globalize,coords,x,Tripod.frame,survey,image,Tripod.step,xyz,cross,add,sm,sub]
    fun_prop

def extend (s : U) : Placement U where
  f t := (M.survey K s).frame.basis.trans (M.survey K t).frame.basis.symm
  rigid t p q := by
    simp only [Homeomorph.trans_apply]
    rw [rigid_inv (show Rigid (M.survey K t).frame.basis from (M.survey K t).frame.rigid),
      Frame.rigid]
  cont _ := (M.varying K continuous_const).2
  back _ hp := (M.survey K s).frame.basis.symm.continuous.comp (M.varying K hp).1

theorem agrees (s t : U) {p} (h : p ∈ A.front) :
    (M.extend K s).f t (M.f s p) = M.f t p := by
  obtain ⟨⟨x,y⟩,m,rfl⟩ := h
  apply (M.survey K t).frame.basis.injective
  change (M.survey K t).frame.basis ((M.survey K t).frame.basis.symm
    ((M.survey K s).frame.basis (M.image s x y))) = (M.survey K t).frame.basis (M.image t x y)
  rw [Homeomorph.apply_symm_apply,M.read K s m,M.read K t m]

theorem stationary (s t : U) (fix : ∀ p ∈ A.front, M.f s p = M.f t p) (p : Point) :
    (M.extend K s).f t p = p := by
  have e : M.survey K s = M.survey K t := by
    unfold survey
    rw [Tripod.mk.injEq]
    exact ⟨fix _ ⟨_,K.o,rfl⟩,fix _ ⟨_,K.a,rfl⟩,fix _ ⟨_,K.b,rfl⟩,rfl⟩
  simp only [extend,Homeomorph.trans_apply,e,Homeomorph.symm_apply_apply]

#print axioms agrees
#print axioms stationary
end Trace
end FreeNet.Distributed.Twelve.Hinge
