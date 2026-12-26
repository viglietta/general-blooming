import StripPositiveHub
import StripPositiveBridge
import StripPositiveSupports

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot step step_pos)
open SaddleMount.ExplicitNormal (dot rotate reflect)
open SaddleKin (V Frame sm sq sub add)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open ShellScale (tiny tiny_anti)
open SaddleMount.EffectivePlane (cross)
open SaddleMount.ExplicitNormal (dot_comm dot_sub)
open SaddleMount.Strip (value)
open SaddleKin (frontN across coords)
open SaddleMount.Strip.Source.Station (supportRaw supportRaw_eq)
variable {m : ℕ} (J : SingleCut.Instance m)
open PairedInteger.Strip.Topology (digitsNeeded)
variable (j : ℕ)

def hubPin := tangentPlane (originPlane J j) (hubRaw J) (accuracy J j)
def hubSide := fresh (SaddleMount.Strip.parameter (accuracy J j)) (originPlane J j) (hubPin J j)

theorem hub_nonzero : (hubRaw J).1 ≠ 0 := by
  intro e
  have g := (oldDock J).sx
  rw [←normal_hub] at g
  simp [raw,normal,e,lift,SaddleKin.point,SaddleKin.sq,SaddleKin.dot] at g

theorem hub_box (i : ℕ) (h : i < sideCount J (Scheme.root J)) :
    len (asV (hub J i)) ≤ 2*2^digitsNeeded J :=
  Topology.nominal_box J _ ⟨i,h⟩

theorem dock_bound : len (oldDock J).origin ≤ 2*2^digitsNeeded J := by
  let T : ℝ := 2*2^(digitsNeeded J)
  have q := (sizes J (Scheme.root J)).1
  have a : len (asV (hub J 0)) ≤ T := hub_box J _ (by omega)
  have b : len (asV (hub J 1)) ≤ T := hub_box J _ (by omega)
  have e : (oldDock J).origin = sm (1/2) (add (asV (hub J 0)) (asV (hub J 1))) := by
    rw [asV,asV,(first_pair J).1,(first_pair J).2]
    ext <;> simp only [oldDock,Scale.dock,SaddleKin.dockFrame,SaddleKin.acrossOrigin,
      SaddleKin.point,coords,DividerSpine.Chain.onto,sm,add] <;> ring
  rw [e,sm_len,abs_of_pos (by norm_num)]
  change _ ≤ T
  linarith only [a,b,add_le (asV (hub J 0)) (asV (hub J 1))]

theorem hub_near (h : digitsNeeded J + 1 ≤ accuracy J j) :
    Near (normalBits (accuracy J j)) (hubRaw J) (hubPin J j) ∧
      dot (hubPin J j).1 (originPlane J j).1 = 0 := by
  have p : (datum J).1 ≠ 0 := by
    intro e
    have v := congrArg (fun x : Vec => x.2.2) e
    simp [datum,supportRaw] at v
  have q := (sizes J (Scheme.root J)).1
  have y := hub_box J 0 (by omega)
  have x : within (accuracy J j) (hub J 0) := by
    change sq (asV (hub J 0)) ≤ _
    rw [←len_sq]
    apply pow_le_pow_left₀ (nonneg _) (y.trans _) 2
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) h
  have z := face_plane (hub J 0) (hub J 1-hub J 0) (datum J).1 (hub J 2-hub J 0)
  exact tangent_fixed (fixed p (base_zero J none 0) x le_rfl)
    (hub_nonzero J) z.2.2.1 z.1 x le_rfl

structure DockAt (M : ℝ) where
  G : Frame
  shift : sep G.origin (oldDock J).origin ≤ (1+M)*step (j+11)
  direction : sep G.x (oldDock J).x ≤ step (j+11)
  first : ∀ P : R, (G.basis P).1 = SaddleMount.EffectivePlane.residual (hubPin J j) P

theorem hub_frame {M : ℝ} (h : digitsNeeded J + 1 ≤ accuracy J j)
    (f : len (oldDock J).origin ≤ M) : Nonempty (DockAt J j M) := by
  obtain ⟨z,e⟩ := hub_near J j h
  have a := z.ray.2
  have c : |((hubPin J j).2:ℝ)-offset (hubRaw J)| ≤ step (normalBits (accuracy J j)) := z.offset
  rw [normal_hub] at a
  rw [offset_hub] at c
  have w : step (normalBits (accuracy J j)) ≤ step (j+11) :=
    tiny_anti (by have := allowances J j;unfold normalBits;omega)
  obtain ⟨W,u,v,g⟩ := Topology.dock_frame (series_arm J j false).base z.unit e (a.trans w)
    (c.trans w) f
  exact ⟨⟨W,u,by rw [v];exact a.trans w,g⟩⟩

#print axioms hub_frame
#print axioms dock_bound
end PairedInteger.Strip.Socket
end
