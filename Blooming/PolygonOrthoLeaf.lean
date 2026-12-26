import PolygonOrthoBasis

noncomputable section
namespace SaddlePolygon.Ortho
open FreeNet SaddleKin Real
open SaddleShell (mix3 sqDist Placement)
variable {E V : Type} [Fintype E] [Fintype V]

theorem level (i : Pin E V) (p : Point) :
    Q (1/(rho E V)^3) ((rho E V)^10) (moved (asSpin flat) i p.1 p.2) = 0 := by
  rw [placement]
  have hd := ((side i).plate (sc E V) (range i).1 (range i).2).dpos.ne'
  let r := rho E V
  let M := 1/r^3
  let K := r^10
  let t := Root.center i
  rcases i with l|k
  · have h : leftPlane (num l) (2*r^20*num l) K ((rig E V).A l)
        ((rig E V).ptL l p.1 p.2) := rfl
    let d := leftD K ((rig E V).A l)
    let c := slope (2*r^20*num l) K ((rig E V).A l)
    exact (height_left hd h M t (firstFlat d c)).trans
      (mul_eq_zero_of_right _ (ends_flat (sq_leftD K ((rig E V).A l)) c))
  · have h : rightPlane (num k) (2*r^20*num k) K ((rig E V).B k)
        ((rig E V).ptR k p.1 p.2) := rfl
    let d := rightD K ((rig E V).B k)
    let c := -slope (2*r^20*num k) K ((rig E V).B k)
    exact (height_right hd h M t (firstFlat d c)).trans
      (mul_eq_zero_of_right _ (ends_flat (sq_rightD K ((rig E V).B k)) c))

def leaf (i : Pin E V) : Slice where
  frame := axisFrame i
  space p := coords (moved (asSpin flat) i p.1 p.2)
  embedded := moved_inj flat i
  planar p := by
    have eq : Q (1/(rho E V)^3) ((rho E V)^10) (axisFrame i).origin = 0 :=
      (side i).hinge_q (sc E V) (ix i) _
    rw [frame_height _ rfl eq]
    change Q _ _ (moved (asSpin flat) i p.1 p.2) / _ = _
    rw [level,zero_div]
  affine := moved_affine i (asSpin flat)

theorem leaf_read (i : Pin E V) (p : Point) :
    (axisFrame i).basis (coords (moved (asSpin flat) i p.1 p.2)) =
      (((leaf i).chart.f p).1,0,((leaf i).chart.f p).2) :=
  (leaf i).read p

def swap (p : Pt) : Pt := (p.1,p.2.2,p.2.1)

theorem rotate_mix (θ : ℝ) (p q : Pt) (u : ℝ) :
    SaddleShell.turn 0 0 θ (swap (mix3 p q u)) =
      mix3 (SaddleShell.turn 0 0 θ (swap p)) (SaddleShell.turn 0 0 θ (swap q)) u := by
  ext <;> simp only [mix3,swap,SaddleShell.turn] <;> ring

def setAngle (i : Pin E V) (θ : ℝ) : Placement where
  f p := (axisFrame i).basis.symm (SaddleShell.turn 0 0 (θ-π) (swap p))
  cont := by unfold SaddleShell.turn swap; fun_prop
  rigid p q := by
    rw [symm_rigid,SaddleShell.turn_rigid]
    simp only [sqDist,swap]
    ring
  affine p q u := by rw [rotate_mix,symm_mix]

theorem read_angle (i : Pin E V) (θ : ℝ) (p : Pt) :
    (axisFrame i).basis ((setAngle i θ).f p) =
      ((SaddleShell.inLeaf θ (-p.1) p.2.2).1,(SaddleShell.inLeaf θ (-p.1) p.2.2).2,p.2.1) := by
  change (axisFrame i).basis ((axisFrame i).basis.symm
    (SaddleShell.turn 0 0 (θ-π) (swap p))) = _
  rw [Homeomorph.apply_symm_apply]
  ext <;> simp [SaddleShell.turn,swap,SaddleShell.inLeaf,cos_sub,sin_sub]
  ring

theorem place_motion (x : Pin E V → ℝ) (i : Pin E V) (p : Point) :
    (setAngle i (incl x i)).f ((leaf i).front p) =
      coords (moved (asSpin x) i p.1 p.2) := by
  apply (axisFrame i).basis.injective
  have h := exact_turn i flat x p.1 p.2
  dsimp only at h
  rw [leaf_read i p,end_incl] at h
  exact (Homeomorph.apply_symm_apply (axisFrame i).basis _).trans h

theorem place_start (G : Network E V) (a : E → Bool) (i : Pin E V) (p : Point) :
    (setAngle i (incl (advance (G.start a)) i)).f ((leaf i).front p) =
      coords (moved ((rig E V).angles (G.start a)) i p.1 p.2) := by
  rw [place_motion,start_angles]

theorem leaf_metric (x : Pin E V → ℝ) (i : Pin E V) (p q : Point) :
    (((leaf i).chart.f p).1-((leaf i).chart.f q).1)^2 +
      (((leaf i).chart.f p).2-((leaf i).chart.f q).2)^2 =
    sqDist (coords (moved (asSpin x) i p.1 p.2)) (coords (moved (asSpin x) i q.1 q.2)) := by
  rw [← place_motion x i p,← place_motion x i q,Placement.rigid]
  simp [sqDist,Slice.front]

#print axioms SaddlePolygon.Ortho.leaf_metric
#print axioms SaddlePolygon.Ortho.place_start

end SaddlePolygon.Ortho
