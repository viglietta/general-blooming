import DividerFilm
import DividerPoint
noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

open SaddleShell SaddleShell.DividerMotion Scheme
variable {U : Type} [TopologicalSpace U] {Z S} {A : Z.Joints S} {σ : ℝ} {u v : U}

def small (r σ : ℝ) : Prop := |Real.sin σ| ≤ r^45 ∧ 0 ≤ Real.cos σ

theorem near {r : ℝ} (p : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ, 0 < σ → σ ≤ ε → small r σ := by
  have a : IsOpen ({s : ℝ | |Real.sin s| < r^45} ∩ {s : ℝ | 0 < Real.cos s}) :=
    (isOpen_lt Real.continuous_sin.abs (continuous_const (y:=r^45))).inter
      (isOpen_lt (continuous_const (y:=(0:ℝ))) Real.continuous_cos)
  obtain ⟨e,h,f⟩ := Metric.isOpen_iff.mp a 0
    (by simp [pow_pos p 45])
  refine ⟨e/2,by positivity,fun σ hp hs => ?_⟩
  have w := f (show σ ∈ Metric.ball (0:ℝ) e by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]; linarith)
  exact ⟨w.1.le,w.2.le⟩

theorem locked (Z : Scheme I) (S : Scale I r D) (h : small r σ) :
    ((bent I σ).pose Z S (Twelve.home I)).Closed r D := by
  have f (j : ℕ) :
      |Real.sin (direction j * σ)| ≤ levels r D j ∧ 0 ≤ Real.cos (direction j * σ) := by
    unfold direction
    split <;> simp only [one_mul,neg_mul,Real.sin_neg,abs_neg,Real.cos_neg] <;>
      exact ⟨h.1.trans (Pose.floor S _),h.2⟩
  constructor
  · intro i
    simp only [Angles.pose,Angles.left]
    exact f (2*i.val)
  · intro i
    simp only [Angles.pose,Angles.right]
    exact f (2*i.val+1)

namespace Film
variable (M : Film A u v) (h0 : A.At 0 σ (Front.dial r (Twelve.home I)))
def clear := ∀ t (i j : Blade I), i ≠ j → ∀ x ∈ interior (Front.blade Z S i),
  ∀ y ∈ interior (Front.blade Z S j),
  (M.sheet (.inr i)).f t (site A (.inr i) x) ≠ (M.sheet (.inr j)).f t (site A (.inr j) y)

include h0
theorem no_fold [PreconnectedSpace U] (hD : RoomFor I D) (hs : small r σ)
    (ok : M.clear) : I.canReverse := by
  let F := M.flight h0
  have h := M.start h0
  have ap : F.apart := by
    intro t i j ne x hx y hy
    rw [M.blade h0 i (interior_subset hx),M.blade h0 j (interior_subset hy)]
    exact ok _ _ _ ne _ hx _ hy
  by_contra no
  have c (z) : (Front.rig Z S).circle (F.tipRead z) := fun i => (F.blade_fits h z i).1
  have q := Front.trapped_from Z S (F.angles h) F.tipRead hD F.continuous c
    (fun j p => (F.continuous_angles h j p).1) (fun j p => (F.continuous_angles h j p).2)
    (F.safe h ap) (F.origin h) (by rw [F.angles_start h]; exact locked Z S hs) no v
  apply detect Z S (b:=F.tipRead v) (c v) q.1 Z.D.leftHub
  intro x hx
  have e := F.blade h v (.inl Z.D.leftHub) x
  rw [Front.hub,M.root_end h0,M.blade h0 _ hx,M.endAt _ _ hx] at e
  have g := congrArg (fun p : Point => Q (1/r^3) (r^10) ⟨p.1,p.2.1,p.2.2⟩) e
  exact g.symm.trans ((Front.soundL Z S Z.D.leftHub).coplanar x)

#print axioms no_fold
end Film
end FreeNet.Distributed.Twelve.Hinge
