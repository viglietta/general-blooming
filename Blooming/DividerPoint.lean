import DividerSite
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell SaddleShell.DividerMotion Scheme

theorem interpolation (d : FreeNet.Layout (Distributed.X (Bits I) (Rows I)) (Distributed.Y (Bits I) (Rows I)))
    (b : Spins I) (l : Row I) (x y t : ℝ) :
    let f := fun u v => Q (1/r^3) (r^10) (d.rotL b l u v)
    f (t*x) (t*y) = t*f x y + (1-t)*f 0 0 := by
  dsimp only [FreeNet.Layout.rotL,turnAt,FreeNet.Layout.ptL]
  generalize d.dir (.inl l) = D'
  generalize d.pinL l = P
  generalize SaddleMount.Pair.slope d.r (2*d.r^20*d.row l) (d.A l) = c
  simp only [Q,transform,add,sub,sm,cross]
  ring

theorem detect {b : Spins I} (cir : (Front.rig Z S).circle b)
    (h : (Front.rig Z S).inner b) (l : Row I)
    (e : ∀ x ∈ Front.blade Z S (.inl l), Q (1/r^3) (r^10)
      ((Front.rig Z S).rotL b l x.1 x.2) = 0) : False := by
  obtain ⟨⟨x,y⟩,p⟩ := ((Z.board S).bladeL l).poly.full
  have m : (x,y) ∈ interior (Front.blade Z S (.inl l)) := p
  have g : Continuous (fun t : ℝ => (t*x,t*y)) := by fun_prop
  have inside := (isOpen_interior.preimage g).mem_nhds
    (show (1:ℝ) ∈ (fun t : ℝ => (t*x,t*y)) ⁻¹' interior (Front.blade Z S (.inl l)) by simpa using m)
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp inside
  have q := ball (show 1-δ/2 ∈ Metric.ball (1:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have eq := interpolation (r:=r) (I:=I) (Front.rig Z S) b l x y (1-δ/2)
  dsimp only at eq
  have p1 := e (x,y) (interior_subset m)
  have p2 := e ((1-δ/2)*x,(1-δ/2)*y) (interior_subset q)
  dsimp only at p1 p2
  rw [p1,p2,mul_zero,zero_add] at eq
  have z : 0 < Q (1/r^3) (r^10) ((Front.rig Z S).rotL b l 0 0) :=
    (Front.rig Z S).off_plane cir h l
  exact (mul_pos (show 0 < 1-(1-δ/2) by linarith) z).ne' eq.symm

#print axioms detect
end FreeNet.Distributed.Twelve.Hinge
