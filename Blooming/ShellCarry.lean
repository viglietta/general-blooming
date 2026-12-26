import ShellAxes

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {i j : ι} {P Q : Point} {m n : Option ι}

namespace Cuts.Mark

theorem root_front (a : C.Mark none) (h : a.height = 0) (i : ι) :
    ∃ u, 0 ≤ u ∧ F.proj i (a.world 0) = (u,0) := by
  have hr := a.local_front h (F.root i) (by rw [F.droot]; exact (F.dx_bounds i).1)
  exact ⟨_,hr,(F.rootBasis i _).trans (Prod.ext rfl h)⟩

theorem root_rear (a : C.Mark none) (h : a.Rear) (i : ι) :
    ∃ v, 0 ≤ v ∧ F.proj i (a.world 0) = (F.dx i+v,(F.panel none).t) := by
  have hr := a.local_rear h (F.root i)
  rw [F.droot] at hr
  refine ⟨_,sub_nonneg.mpr hr,(F.rootBasis i _).trans (Prod.ext ?_ h)⟩
  exact (add_sub_cancel _ _).symm

theorem blade_front (a : C.Mark (some i)) (h : a.height = 0) :
    ∃ r, 0 ≤ r ∧ F.proj i (a.world 0) = ray 0 0 (F.φ i) r := by
  have hr := a.local_front h (F.blade i) (by rw [F.dleaf]; exact (F.dy_bounds i).1)
  refine ⟨_,hr,(F.leafBasis i _).trans ?_⟩
  unfold height at h
  simp [inLeaf,ray,h]

theorem blade_rear (a : C.Mark (some i)) (h : a.Rear) :
    ∃ r, 0 ≤ r ∧ F.proj i (a.world 0) = ray (F.dx i) (F.panel none).t (F.φ i) r := by
  have hr := a.local_rear h (F.blade i)
  rw [F.dleaf] at hr
  refine ⟨_,sub_nonneg.mpr hr,(F.leafBasis i _).trans ?_⟩
  have hm := miter (F.angle i) (F.panel none).t (F.panel (some i)).t
  unfold Rear height at h
  rw [h]
  simp only [ray,inLeaf,Prod.mk.injEq,Family.dx] at hm ⊢
  constructor <;> linarith [hm.1,hm.2]

theorem on_bridge (a : C.Mark none) (h : a.height ≠ 0) (hr : ¬ a.Rear) :
    OnSide (F.panel none).K C.bridge a.pos.1 a.pos.2.1 a.pos.2.2 ∧ a.mode = none := by
  have hm := a.material
  unfold Rear at hr
  unfold height localAt at hr h
  cases he : a.mode <;> rw [he] at hm h hr
  · refine ⟨?_,rfl⟩
    rcases hm with ⟨_,h0|h1⟩|⟨j,hj,hs⟩
    · simp [Panel.trace,placed,h0] at h
    · simp [Panel.trace,placed,h1] at hr
    rw [show C.bridge = j from Option.some.inj hj]
    exact hs
  · simp [Panel.trace,pose] at h

def bridgeFoot (C : Cuts F) : Set Point :=
  {Q | ∃ x y, OnSide (F.panel none).K C.bridge x y 0 ∧
    Q = (F.panel none).E.f (x,y,0)}

theorem bridge_tube (a : C.Mark none) (h : a.height ≠ 0) (hr : ¬ a.Rear) :
    ∃ Q ∈ bridgeFoot C, sqDist (a.world 0) Q ≤ (20*radius μ)^2 := by
  let M := F.panel none
  obtain ⟨hs,he⟩ := a.on_bridge h hr
  obtain ⟨z,w,hz,hx,hy⟩ := M.F.side_travel hs
  refine ⟨_,⟨z,w,hz,rfl⟩,?_⟩
  have hδ := radius_pos M.F.small.1
  have hl := thickness M.F.small M.size.1.2
  have hp : a.pos.2.2 ∈ UnitRange := a.exterior.1.1
  have ht : |a.pos.2.2*M.t| ≤ radius μ := by
    rw [abs_of_nonneg (mul_nonneg hp.1 M.positive.le)]
    linarith [mul_le_of_le_one_left M.positive.le hp.2]
  simp only [world,localAt,he,Panel.trace,(F.panel none).E.rigid]
  exact (Panel.tube_square (x := a.pos.1) (y := a.pos.2.1) (z := z) (w := w)
    hδ (by linarith) (by linarith) ht).trans (by nlinarith)

end Cuts.Mark

namespace Axes
variable (A : Axes F) {φ : ℝ}

open Classical in
def swing (a : C.Mark (some i)) (φ : ℝ) : Point :=
  if a.Rear then A.rotate i (F.dx i) (F.panel none).t φ (a.world 0)
  else A.rotate i 0 0 φ (a.world 0)

@[simp] theorem swing_start (a : C.Mark (some i)) :
    A.swing a (F.φ i) = a.world 0 := by simp [swing]

theorem swing_cont (a : C.Mark (some i)) : Continuous (A.swing a) := by
  unfold swing
  by_cases h : a.Rear
  · simp only [h,ite_true]
    exact A.rotate_cont _ _ _ _
  · simp only [h,ite_false]
    exact A.rotate_cont _ _ _ _

theorem front_ray (a : C.Mark (some i)) (h : ¬ a.Rear) (φ : ℝ) :
    ∃ r, 0 ≤ r ∧ F.proj i (A.swing a φ) = ray 0 0 φ r ∧
      (r = 0 → ∀ θ, A.swing a θ = a.world 0) := by
  obtain ⟨r,hr,he⟩ := a.blade_front (a.zero_or_rear.resolve_right h)
  simp only [swing,h,ite_false]
  refine ⟨r,hr,A.rotate_ray he φ,?_⟩
  intro h0 θ
  exact A.rotate_center (by simpa [ray,h0] using he) θ

theorem back_ray (a : C.Mark (some i)) (h : a.Rear) (φ : ℝ) :
    ∃ r, 0 ≤ r ∧ F.proj i (A.swing a φ) = ray (F.dx i) (F.panel none).t φ r ∧
      (r = 0 → ∀ θ, A.swing a θ = a.world 0) := by
  obtain ⟨r,hr,he⟩ := a.blade_rear h
  simp only [swing,h,ite_true]
  refine ⟨r,hr,A.rotate_ray he φ,?_⟩
  intro h0 θ
  exact A.rotate_center (by simpa [ray,h0] using he) θ

theorem swing_tube (a : C.Mark (some i)) (φ : ℝ) :
    ∃ P ∈ (F.panel (some i)).front,
      sqDist (A.swing a φ) (A.rotate i 0 0 φ P) ≤ (20*radius μ)^2 := by
  obtain ⟨P,hp,h⟩ := a.tube (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)
  refine ⟨P,hp,?_⟩
  unfold swing
  split
  · exact A.rotate_bound i φ h
  · rw [A.rotate_rigid]
    linarith [sq_nonneg (radius μ)]

end Axes
end
end SaddleShell
