import StripPositiveDock
import StripPositiveSeat
import StripPositiveCarry

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius radial radial_spec rootPlane normalBits)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement Side bridgeCoordinates)
open SaddleKin (V Frame point sm sq sub)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {m : ℕ} {J : SingleCut.Instance m} {ε M : ℝ} {a c : Plane}
  {A : Assembly J} {B : Setup (build J) (explicit_scale J) ε M}
open SaddleMount.Strip (fresh firstSide firstSide_data world_inner)
open SaddleMount.ExplicitNormal (dot_comm)
open Socket (ray)
open SaddleShell.DividerMotion (Original)

variable {n : Plane} {r : ℚ} {G : Placement} {F : Frame} {d : ℕ} {C : Cycle d}

theorem dock_identity {P : Point} (s : Side)
    (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : ∀ x y, s.slack x y 0 = (firstSide hr ha hn hp).slack x y 0) :
    (bridgeCoordinates s P).1 = residual n (world a P) := by
  obtain ⟨u,v,w,_⟩ := firstSide_data hr ha hn hp
  have z := h P.1 P.2.1
  simp only [Side.slack,u,v,w,zero_mul,add_zero] at z
  rw [SaddleMount.EffectivePlane.residual,world_inner,dot_comm a.1 n.1,hp,Rat.cast_zero,mul_zero,add_zero]
  simp only [bridgeCoordinates,SaddleShell.excess]
  linarith only [z]

theorem dock_first {e : (C.original G).Edge}
    (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (wf : G.f = world a) (c : C.Supported G (C.addr G e) (fresh r a n)) (P : Point) :
    ((dockBasis G ((C.original G).side e)).basis P).1 = residual n P := by
  have z : Seam.Exact (C.original G) e (firstSide hr ha hn hp) := by
    apply Seam.supports_exact
    exact C.supports G wf e c
  obtain ⟨Q,rfl⟩ := G.onto P
  rw [dockBasis_read,wf]
  exact dock_identity _ hr ha hn hp z.unique

theorem dock_frame (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (x : sep (ray n) F.x ≤ ε)
    (c : |(n.2:ℝ)-SaddleKin.dot F.x F.origin| ≤ ε)
    (h : len F.origin ≤ M) :
    ∃ W : Frame, sep W.origin F.origin ≤ (1+M)*ε ∧ W.x = ray n ∧
      ∀ P : Point, (W.basis P).1 = residual n P := by
  let p := ray n
  let q := ray a
  have y : sq p = 1 := Socket.unit_real hn
  have z : sq q = 1 := Socket.unit_real ha
  have u : SaddleKin.dot p q = 0 := by rw [show SaddleKin.dot p q = (dot n.1 a.1:ℝ)
    from lift_dot _ _,hp,Rat.cast_zero]
  let t := (n.2:ℝ)-SaddleKin.dot p F.origin
  let o := SaddleKin.add (sm t p) F.origin
  let W : Frame := {
    origin := o
    y := q
    z := SaddleKin.cross p q
    sy := z
    sz := by rw [Frame.cross_length,y,z,u];norm_num
    orth := by simp only [SaddleKin.cross,SaddleKin.dot];ring }
  have d : W.x = p := by
    have g (p q : V) : SaddleKin.cross q (SaddleKin.cross p q) =
        sub (sm (sq q) p) (sm (SaddleKin.dot p q) q) := by
      ext <;> simp only [SaddleKin.cross,SaddleKin.sq,SaddleKin.dot,sub,sm] <;> ring
    change SaddleKin.cross q (SaddleKin.cross p q) = _
    rw [g,z,u]
    ext <;> simp [sub,sm]
  refine ⟨W,?_,d,?_⟩
  · change len (sub o F.origin) ≤ _
    rw [show sub o F.origin = sm t p by ext <;> simp [o,SaddleKin.add,sub],sm_len,unit_len y,mul_one]
    exact small_residual x c h
  intro P
  have g : SaddleKin.dot p o = n.2 := by
    rw [show SaddleKin.dot p o = t*sq p+SaddleKin.dot p F.origin by
      simp only [o,SaddleKin.add,sm,SaddleKin.sq,SaddleKin.dot];ring,y,mul_one]
    exact sub_add_cancel _ _
  change SaddleKin.dot W.x (sub (SaddleKin.point P) o) = _
  rw [d,dot_diff,g,Frame.flip]
  rfl

#print axioms dock_first
#print axioms dock_frame
end PairedInteger.Strip.Topology
end
