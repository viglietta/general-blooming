import DividerPhaseInsideShell
import ShellCreaseFit

noncomputable section
namespace SaddleShell.DividerMotion
open ActualFaces Set
variable {μ t : ℝ} {A : Plate μ t} {P : Point}

theorem Plate.Face.of_prolong (s : Panel.Sized A.K μ t) {a : A.Face}
    (hp : P ∈ a.polygon) (back : prolong a.polygon P) :
    P ∈ relativeInterior a.polygon := by
  rw [test_relative s a hp]
  let M := cellModel A s
  obtain ⟨x,hx,inter⟩ := witness_region s a
  obtain ⟨u,hu,hm⟩ := back _ ⟨x,hx,rfl⟩
  intro j ne
  have h := ((polygon_system s a _).mp hm).2 j
  change 0 ≤ test M j (mix3 P (M.physical x) u) at h
  rw [test_line M j,test_at] at h
  apply lt_of_le_of_ne (((polygon_system s a _).mp hp).2 j)
  intro e
  change 0 = test M j P at e
  rw [← e,mul_zero,zero_add] at h
  exact (mul_neg_of_neg_of_pos hu (inter _ ne)).not_ge h

theorem prolong_rigid {C : Set Point} {f : Point → Point}
    (rigid : ∀ p ∈ C, ∀ q ∈ C, sqDist (f p) (f q) = sqDist p q)
    (hp : P ∈ C) (extn : prolong (f '' C) (f P)) : prolong C P := by
  intro Q hq
  obtain ⟨u,hu,R,hr,e⟩ := extn (f Q) ⟨Q,hq,rfl⟩
  refine ⟨u,hu,?_⟩
  have eq : R = mix3 P Q u := by
    apply Placement.dist_zero
    rw [Placement.mix_dist,← rigid _ hr _ hp,← rigid _ hr _ hq,← rigid _ hp _ hq,
      ← Placement.mix_dist,← e]
    simp [sqDist]
  exact eq ▸ hr

def planarLift (x : ℝ × ℝ) : Point := (x.1,x.2,0)

theorem planar_back {C : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ interior C) :
    prolong (planarLift '' C) (planarLift x) := by
  rintro _ ⟨y,hy,rfl⟩
  let p (u : ℝ) := ((1-u)*x.1+u*y.1,(1-u)*x.2+u*y.2)
  have c : Continuous p := by unfold p; fun_prop
  have h : p ⁻¹' C ∈ nhds (0:ℝ) := c.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (by simpa [p] using hx : p 0 ∈ interior C))
  obtain ⟨δ,hd,m⟩ := Metric.mem_nhds_iff.mp h
  have hn : -δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith
  exact ⟨-δ/2,by linarith,p (-δ/2),m hn,by simp [mix3,planarLift,p]⟩

end SaddleShell.DividerMotion

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t u : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)
  {d e : X.layout.Face}

theorem placed_avoid (G : T.Physical) (h0 : T.Safe 0)
    {f : X.layout.Face → Point → Point}
    (rigid : ∀ d, ∀ p ∈ X.polygon d, ∀ q ∈ X.polygon d, sqDist (f d p) (f d q) = sqDist p q)
    (safe : ∀ d e, ∀ p ∈ X.polygon d, ∀ q ∈ X.polygon e, f d p = f e q → p = q)
    (ne : d ≠ e) :
    Disjoint (relativeInterior (f d '' X.polygon d)) (f e '' X.polygon e) := by
  apply Set.disjoint_left.mpr
  intro p h j
  obtain ⟨a,ha,rfl⟩ := member h
  obtain ⟨b,hb,eq⟩ := j
  have m := prolong_rigid (rigid d) ha (backward h)
  have hx := Plate.Face.of_prolong (G.sized (X.unpack d).1) (a := (X.unpack d).2) ha m
  exact X.avoid G h0 safe ne hx hb eq.symm

theorem moving_disjoint (G : T.Physical) (h : ∀ v ∈ UnitRange, T.Safe v)
    (ne : d ≠ e) (hu : u ∈ Icc (0:ℝ) 4) :
    Disjoint (relativeInterior ((fun p => X.move d p u) '' X.polygon d))
      ((fun p => X.move e p u) '' X.polygon e) := by
  apply X.placed_avoid G (h _ ⟨le_rfl,zero_le_one⟩) (f := fun i p => X.move i p u)
    (fun _ _ hp _ hq => X.moving_rigid hp hq hu) _ ne
  intro i j p hp r hr eq
  rcases hu.1.eq_or_lt with h'|h'
  · subst u
    rwa [X.at_start hp,X.at_start hr] at eq
  exact ((X.moving_exact h hp hr ⟨h',hu.2⟩).mp eq).1

theorem draw_disjoint (G : T.Physical) (h0 : T.Safe 0) (s : X.StrictDrawing)
    (ne : d ≠ e) :
    Disjoint (interior (X.draw d '' X.polygon d)) (X.draw e '' X.polygon e) := by
  apply Set.disjoint_left.mpr
  intro p h j
  obtain ⟨a,ha,rfl⟩ := interior_subset h
  obtain ⟨b,hb,eq⟩ := j
  have hp := planar_back h
  rw [Set.image_image] at hp
  have m := prolong_rigid (f := fun y => planarLift (X.draw d y))
    (fun _ hy _ hz => by
      simpa [planarLift,sqDist,dist2] using s.rigid d _ hy _ hz) ha hp
  have hx := Plate.Face.of_prolong (G.sized (X.unpack d).1) (a := (X.unpack d).2) ha m
  exact X.draw_avoid G h0 s ne hx hb eq.symm

#print axioms placed_avoid
#print axioms moving_disjoint
#print axioms draw_disjoint
end FreeNet.Distributed.DividerTree.Slabs.Actual
