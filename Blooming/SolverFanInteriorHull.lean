import SolverFanJointInterior
import SolverSpineSeparate
import SolverSampleFence

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point)
open Book.Spine (size side area ip edge radial bary side_weight lagrange)
open FanSample.Deck (vertices)
open FiniteDrawing (Data polygon single)
set_option maxHeartbeats 360000
variable {ι α : Type} {D : Data α} {i : ι → α} {F : ι → Face}
    {f : Face} {u v : Weights} {S : Set Point}

private theorem coordinates {x y : Point} {a b c d : ℝ} (nz : 0 < area x y)
    (eq : a • y + b • x = c • y + d • x) : a = c ∧ b = d := by
  have w := congrArg (side x y) eq
  rw [side_weight,side_weight] at w
  have k := congrArg (side y x) eq
  rw [add_comm (a • y),add_comm (c • y),side_weight,side_weight] at k
  have nz' : 0 < area y x := by
    rw [lagrange,show ip y x = ip x y by unfold ip; ring,mul_comm,← lagrange]
    exact nz
  exact ⟨mul_right_cancel₀ nz.ne' w,mul_right_cancel₀ nz'.ne' k⟩

theorem unique_weights (nz : 0 < size f) (h : f.atPoint u = f.atPoint v) : u = v := by
  have k := congrArg (fun p => p - f.hi) h
  change f.atPoint u - f.hi = f.atPoint v - f.hi at k
  cases u
  cases v
  rw [bary,bary] at k
  obtain ⟨rfl,rfl⟩ := coordinates (x := edge f) (y := radial f) nz k
  rfl

private def supported (f : Face) (S : Set Point) (u : Weights) :=
  (f.apex ∉ S → u.a = 0) ∧ (f.lo ∉ S → u.b = 0) ∧ (f.hi ∉ S → u.a + u.b = 1)

private theorem blend (f : Face) (u v : Weights) {s t : ℝ} (e : s+t = 1) :
    s • f.atPoint u + t • f.atPoint v =
      f.atPoint ⟨s*u.a+t*v.a,s*u.b+t*v.b⟩ := by
  ext <;> simp only [Face.atPoint,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    linarith only [congrArg (· * f.hi.1) e,congrArg (· * f.hi.2.1) e,congrArg (· * f.hi.2.2) e]

private theorem exists_supported :
    convexHull ℝ (vertices f ∩ S) ⊆ {p | ∃ w, supported f S w ∧ p = f.atPoint w} := by
  refine convexHull_min ?_ ?_
  · rintro p ⟨a|a|a,h⟩
    · subst p
      exact ⟨⟨1,0⟩,by simp [supported,h],by simp [Face.atPoint]⟩
    · subst p
      exact ⟨⟨0,1⟩,by simp [supported,h],by simp [Face.atPoint]⟩
    rw [Set.mem_singleton_iff] at a
    subst p
    exact ⟨⟨0,0⟩,by simp [supported,h],by simp [Face.atPoint]⟩
  rintro _ ⟨u,⟨a,b,c⟩,rfl⟩ _ ⟨v,⟨g,h,k⟩,rfl⟩ s t _ _ e
  refine ⟨_,⟨?_,?_,?_⟩,blend _ u v e⟩
  · intro p
    simp [a p,g p]
  · intro p
    simp [b p,h p]
  intro p
  dsimp only
  linarith only [e,congrArg (s * ·) (c p),congrArg (t * ·) (k p)]

theorem owns (nz : 0 < size f) (a : 0 < u.a) (b : u.middle)
    (h : f.atPoint u ∈ convexHull ℝ (vertices f ∩ S)) : vertices f ⊆ S := by
  obtain ⟨v,⟨x,y,z⟩,e⟩ := exists_supported h
  have r := unique_weights nz e
  subst v
  rintro p (k|k|k)
  · rw [k]
    exact Classical.byContradiction fun s => a.ne' (x s)
  · rw [k]
    exact Classical.byContradiction fun s => b.1.ne' (y s)
  rw [Set.mem_singleton_iff] at k
  rw [k]
  exact Classical.byContradiction fun s => b.2.ne (z s)

#print axioms owns
end TriangleTree.Blade.Joint
