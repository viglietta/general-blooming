import DividerReadAxis

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.General
open SaddleKin SaddleShell Real
open scoped Classical
set_option maxHeartbeats 700000

structure Direction where
  o : V
  d : V
  n : V
  pos : 0 < sq d
  nz : 0 < sq n
  perp : dot n d = 0

namespace Direction
variable (L : Direction)
def frame : Frame :=
  ⟨L.o,normalized L.n,normalized L.d,norm_unit L.nz,norm_unit L.pos,normal_perp L.perp⟩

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
end Direction

variable {U : Type} [TopologicalSpace U]
variable (L : Direction) (a b : Hinge.Placement U)

def shares := ∃ x y, x ≠ y ∧
  (∀ t, b.f t (L.line x) = a.f t (L.line x)) ∧
   ∀ t, b.f t (L.line y) = a.f t (L.line y)

def localMotion (t : U) (p : Point) :=
  L.frame.basis ((a.f t).symm (b.f t (L.frame.basis.symm p)))

theorem localMotion_cont (p : Point) : Continuous fun t => localMotion L a b t p :=
  L.frame.basis.continuous.comp (a.back _ (b.cont _))

theorem localMotion_fixed (h : shares L a b) (t : U) : Fixed (localMotion L a b t) := by
  obtain ⟨x,y,ne,hx,hy⟩ := h
  have eq (v) (e : b.f t (L.line v) = a.f t (L.line v)) :
      localMotion L a b t (Z (v * √(sq L.d))) = Z (v * √(sq L.d)) := by
    rw [← L.on_axis,localMotion,L.frame.basis.symm_apply_apply,e,(a.f t).symm_apply_apply]
  apply pinned (mul_left_injective₀ (sqrt_pos.mpr L.pos).ne' |>.ne ne) _ (eq x (hx t)) (eq y (hy t))
  intro p q
  rw [localMotion,localMotion,L.frame.rigid,rigid_inv (a.rigid t),b.rigid,
    rigid_inv (show Rigid L.frame.basis from L.frame.rigid)]

def spinAt (t : U) := extract L.d 0 (localMotion L a b t X)
theorem spinAt_cont : Continuous (spinAt L a b) :=
  (extract_cont _ _).comp (localMotion_cont L a b X)

def describes (s : U) (p : Spin) := ∀ q, b.f s q = a.f s (L.act p q)

theorem at_origin {s : U} {p : Spin} (ok : Spin.valid L.d p) (h : describes L a b s p) :
    spinAt L a b s = p ∧ Fixed.det (localMotion L a b s) = 1 := by
  have r (x) : localMotion L a b s x = circleMap L.d p x := by
    rw [localMotion,h,(a.f s).symm_apply_apply,L.acts,L.frame.basis.apply_symm_apply]
  have k := L.pos
  have e := (sqrt_pos.mpr k).ne'
  constructor
  · rw [spinAt,r]
    simp only [extract,circleMap,mul_one,mul_zero,sin_zero,cos_zero,sub_zero,add_zero]
    ext <;> dsimp <;> field_simp
    ring
  · rw [Fixed.det,r,r]
    simp only [circleMap,mul_one,mul_zero,sub_zero,add_zero,zero_add,zero_sub]
    unfold Spin.valid at ok
    linear_combination sq L.d * ok + p.1^2*sq_sqrt k.le

theorem recovered [PreconnectedSpace U] (h : shares L a b)
    {s : U} {p : Spin} (ok : Spin.valid L.d p) (origin : describes L a b s p) (t : U) :
    Spin.valid L.d (spinAt L a b t) ∧ describes L a b t (spinAt L a b t) := by
  have u := localMotion_fixed L a b h
  have z := positive (localMotion L a b) u (localMotion_cont L a b) (at_origin L a b ok origin).2 t
  obtain ⟨v,g⟩ := (u t).spin L.pos z
  refine ⟨v,fun q => ?_⟩
  apply (a.f t).symm.injective
  rw [(a.f t).symm_apply_apply]
  apply L.frame.basis.injective
  have y := g (L.frame.basis q)
  unfold localMotion at y
  rw [L.frame.basis.symm_apply_apply] at y
  rw [L.acts]
  exact y.symm

theorem perpendicular (d : V) : ∃ n : V, 0 < sq n ∧ dot n d = 0 := by
  by_cases h : d.x = 0
  · exact ⟨⟨1,0,0⟩,by norm_num [SaddleKin.sq,dot],by simp [dot,h]⟩
  · refine ⟨⟨-d.y,d.x,0⟩,?_,by simp only [dot]; ring⟩
    simp only [SaddleKin.sq,dot]
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg d.y]

end FreeNet.Distributed.Twelve.Hinge.General
