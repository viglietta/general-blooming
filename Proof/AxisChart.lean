import IntegerTriangleMesh
import WholeFrame

noncomputable section
namespace TriangleTree.Book.Attach.AxisChart
open SaddleKin FreeNet Backbone
open Clear (tangentAt tangent_axis tangent_diff)
open SaddleShell (Point sqDist)
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

structure Data (r : ℝ) (a b : V) : Prop where
  segment : Backbone r a b
  lo : FreeNet.Distributed.Twelve.Front.depth r a = 0
  hi : FreeNet.Distributed.Twelve.Front.depth r b = 0

variable {r : ℝ} {a b : V} (h : Data r a b)

theorem tangential {v : V} {k : ℝ} (p : tangentAt k v) : dot (qDir k) v = 0 := by
  simp only [tangentAt] at p
  simp only [dot,qDir,p]
  ring

def frame : Frame where
  origin := a
  y := normalized (qDir (r^10))
  z := direction a b
  sy := norm_unit (q_pos _)
  sz := h.segment.unit
  orth := by
    rw [normalized,Frame.flip,Frame.scalar,Frame.flip (direction a b),
      tangential (tangent_axis h.lo h.hi),mul_zero]

def forward (p : Point) : Point :=
  let v := (frame h).basis p
  (v.2.2,v.1,v.2.1)

def backward (p : Point) : Point :=
  (frame h).basis.symm (p.2.1,p.2.2,p.1)

theorem read_back (p : Point) : forward h (backward h p) = p := by
  simp [forward,backward]

theorem back_read (p : Point) : backward h (forward h p) = p := by
  simp [forward,backward]

theorem square (p q : Point) : sqDist (forward h p) (forward h q) = sqDist p q := by
  refine Eq.trans ?_ ((frame h).rigid p q)
  simp only [forward,sqDist]
  ring

theorem unturn (θ : ℝ) (p : V) :
    forward h (coords (turnAt (direction a b) (Clear.spin θ) a p)) =
    let v := forward h (coords p)
    (v.1,Real.cos θ*v.2.1 - Real.sin θ*v.2.2,
      Real.sin θ*v.2.1 + Real.cos θ*v.2.2) := by
  have q : direction a b = sm (Real.sqrt (sq (direction a b))) (frame h).z := by
    rw [h.segment.unit,Real.sqrt_one]
    ext <;> simp [frame,sm]
  have e := (frame h).entire _ q p (Clear.spin θ)
  have g : (frame h).basis (coords (turnAt (direction a b) (Clear.spin θ) a p)) =
      circleMap (direction a b) (Clear.spin θ) ((frame h).basis (coords p)) := e
  simp only [forward,g]
  simp [circleMap,h.segment.unit,Clear.spin]

theorem edge (t : ℝ) : forward h (coords (trim a b t)) = (t * span a b,0,0) := by
  have g : trim a b t = (frame h).globalize (0,0,t*span a b) := by
    have w := h.segment.positive
    ext <;> simp only [trim,point,SaddleShell.mix3,coords,Frame.globalize,frame,
      direction,add,sm,sub] <;> field_simp <;> ring
  rw [g]
  exact read_back h (t*span a b,0,0)

theorem tip_plane (p : V) :
    (forward h (coords p)).2.2 = (1/Real.sqrt (sq (qDir (r^10)))) * FreeNet.Distributed.Twelve.Front.depth r p := by
  change dot (normalized (qDir (r^10))) (sub p a) = _
  have z := h.lo
  simp only [FreeNet.Distributed.Twelve.Front.depth,Q] at z
  rw [normalized,Frame.flip,Frame.scalar]
  congr 1
  simp only [FreeNet.Distributed.Twelve.Front.depth,Q,qDir,dot,sub]
  linarith only [z]

theorem area {d w : V} {k : ℝ} (x : tangentAt k d) (y : tangentAt k w) :
    dot (cross (normalized (qDir k)) d) w =
      -(1/Real.sqrt (sq (qDir k))) * (1+2*k^2) * (cross d w).z := by
  unfold tangentAt at x y
  unfold normalized
  generalize Real.sqrt (sq (qDir k)) = n
  simp only [dot,cross,sm,qDir,x,y]
  ring

theorem tip_side {p : V} (v : FreeNet.Distributed.Twelve.Front.depth r p = 0) :
    0 < (forward h (coords p)).2.1 ↔ projected a b p < 0 := by
  change 0 < dot (cross (normalized (qDir (r^10))) (direction a b)) (sub p a) ↔ _
  have g : (cross (direction a b) (sub p a)).z = 1/span a b * projected a b p := by
    simp only [direction,sm,cross,projected]; ring
  rw [area (tangent_axis h.lo h.hi) (tangent_diff h.lo v),g,neg_mul,neg_mul,neg_pos]
  have u := h.segment.positive
  have w := q_pos (r^10)
  have l : 0 < 1 / Real.sqrt (sq (qDir (r^10))) * (1+2*(r^10)^2) := by positivity
  have k := mul_pos l (one_div_pos.mpr u)
  rw [←mul_assoc]
  exact ⟨fun e => lt_of_not_ge (fun m => e.not_ge (mul_nonneg k.le m)),
    fun e => mul_neg_of_pos_of_neg k e⟩

#print axioms unturn
#print axioms edge
#print axioms tip_side
end TriangleTree.Book.Attach.AxisChart
end
