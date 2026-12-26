import DividerReadFixed
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleShell Real
open scoped Classical
set_option maxHeartbeats 700000

structure Axis where
  o : V
  d : V
  K : ℝ
  pos : 0 < sq d
  perp : dot (qDir K) d = 0

namespace Axis
variable (L : Axis)
def frame : Frame :=
  ⟨L.o,normalized (qDir L.K),normalized L.d,norm_unit (q_pos _),norm_unit L.pos,normal_perp L.perp⟩

def line (v : ℝ) := coords (add L.o (sm v L.d))
def act (b : Spin) (p : Point) := coords (turnAt L.d b L.o (Frame.xyz p))

theorem on_axis (v : ℝ) : L.frame.basis (L.line v) = Z (v * √(sq L.d)) := by
  rw [← L.frame.basis.apply_symm_apply (Z _)]
  apply congrArg L.frame.basis
  change coords (add L.o (sm v L.d)) = coords (L.frame.globalize (Z _))
  apply congrArg coords
  conv => lhs; rw [norm_times L.pos]
  ext <;> simp only [Frame.globalize,frame,sm,add] <;> ring

theorem acts (b : Spin) (p : Point) :
    L.frame.basis (L.act b p) = circleMap L.d b (L.frame.basis p) :=
  L.frame.entire L.d (norm_times L.pos) _ b
end Axis

variable {U : Type} [TopologicalSpace U]
structure Placement (U : Type) [TopologicalSpace U] where
  f : U → Point ≃ₜ Point
  rigid : ∀ t, Rigid (f t)
  cont : ∀ p, Continuous fun t => f t p
  back : ∀ p : U → Point, Continuous p → Continuous fun t => (f t).symm (p t)

variable (L : Axis) (a b : Placement U)

def sewn := ∃ x y, x ≠ y ∧
  (∀ t, b.f t (L.line x) = a.f t (L.line x)) ∧
   ∀ t, b.f t (L.line y) = a.f t (L.line y)

def relative (t : U) (p : Point) :=
  L.frame.basis ((a.f t).symm (b.f t (L.frame.basis.symm p)))

theorem relative_cont (p : Point) : Continuous fun t => relative L a b t p :=
  L.frame.basis.continuous.comp (a.back _ (b.cont _))

theorem rigid_inv {f : Point ≃ₜ Point} (h : Rigid f) : Rigid f.symm := by
  intro p q
  rw [← h,f.apply_symm_apply,f.apply_symm_apply]

theorem relative_fixed (h : sewn L a b) (t : U) : Fixed (relative L a b t) := by
  obtain ⟨x,y,ne,hx,hy⟩ := h
  have eq (v) (e : b.f t (L.line v) = a.f t (L.line v)) :
      relative L a b t (Z (v * √(sq L.d))) = Z (v * √(sq L.d)) := by
    rw [← L.on_axis,relative,L.frame.basis.symm_apply_apply,e,(a.f t).symm_apply_apply]
  apply pinned (mul_left_injective₀ (sqrt_pos.mpr L.pos).ne' |>.ne ne) _ (eq x (hx t)) (eq y (hy t))
  intro p q
  rw [relative,relative,L.frame.rigid,rigid_inv (a.rigid t),b.rigid,
    rigid_inv (show Rigid L.frame.basis from L.frame.rigid)]

def measured (t : U) := extract L.d 0 (relative L a b t X)
theorem measured_cont : Continuous (measured L a b) :=
  (extract_cont _ _).comp (relative_cont L a b X)

def fits (s : U) (p : Spin) := ∀ q, b.f s q = a.f s (L.act p q)

theorem initial {s : U} {p : Spin} (ok : Spin.valid L.d p) (h : fits L a b s p) :
    measured L a b s = p ∧ Fixed.det (relative L a b s) = 1 := by
  have r (x) : relative L a b s x = circleMap L.d p x := by
    rw [relative,h,(a.f s).symm_apply_apply,L.acts,L.frame.basis.apply_symm_apply]
  have k := L.pos
  have e := (sqrt_pos.mpr k).ne'
  constructor
  · rw [measured,r]
    simp only [extract,circleMap,mul_one,mul_zero,sin_zero,cos_zero,sub_zero,add_zero]
    ext <;> dsimp <;> field_simp
    ring
  · rw [Fixed.det,r,r]
    simp only [circleMap,mul_one,mul_zero,sub_zero,add_zero,zero_add,zero_sub]
    unfold Spin.valid at ok
    linear_combination sq L.d * ok + p.1^2*sq_sqrt k.le

theorem recovered [PreconnectedSpace U] (h : sewn L a b)
    {s : U} {p : Spin} (ok : Spin.valid L.d p) (origin : fits L a b s p) (t : U) :
    Spin.valid L.d (measured L a b t) ∧ fits L a b t (measured L a b t) := by
  have u := relative_fixed L a b h
  have z := positive (relative L a b) u (relative_cont L a b) (initial L a b ok origin).2 t
  obtain ⟨v,g⟩ := (u t).spin L.pos z
  refine ⟨v,fun q => ?_⟩
  apply (a.f t).symm.injective
  rw [(a.f t).symm_apply_apply]
  apply L.frame.basis.injective
  have y := g (L.frame.basis q)
  unfold relative at y
  rw [L.frame.basis.symm_apply_apply] at y
  rw [L.acts]
  exact y.symm

#print axioms initial
#print axioms recovered
end FreeNet.Distributed.Twelve.Hinge
