import GateRim
import CoordSeparation

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


open Filter Topology

def Inside (S : Set Point) (p : Point) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w, Dist.dist w p < ε → PlanarFace (insert w S) → w ∈ S

variable {S : Set Point} {a b c w : Point}

theorem not_line (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ t : ℝ, c-a ≠ t • (b-a) := by
  intro t e
  have eq : mix3 a b t = c := by
    rw [show mix3 a b t = t • (b-a) + a by ext <;> simp [mix3] <;> ring,← e,sub_add_cancel]
  have h : mix3 a b t ∈ S := eq.symm ▸ hc.1
  exact (extreme_edge hc ⟨t,between ha hb ab t h,eq⟩ ha.1 hb.1).elim ac.symm bc.symm

theorem normal {x y : Point} (n : x ≠ 0) (f : ∀ t : ℝ, y ≠ t • x) :
    ∃ z : Point, dot3 z x = 0 ∧ 0 < dot3 z y := by
  suffices ∃ z : Point, dot3 z x = 0 ∧ dot3 z y ≠ 0 by
    obtain ⟨z,h,k⟩ := this
    rcases lt_or_gt_of_ne k with l|l
    · exact ⟨-z,by simp [dot3] at *; linarith,by simp [dot3] at *; linarith⟩
    exact ⟨z,h,l⟩
  by_contra! bad
  obtain ⟨t,h⟩ := align n (y := y)
    (by have u := bad (-x.2.1,x.1,0) (by simp [dot3]; ring); simp [dot3] at u; linarith)
    (by have u := bad (-x.2.2,0,x.1) (by simp [dot3]; ring); simp [dot3] at u; linarith)
    (by have u := bad (0,-x.2.2,x.2.1) (by simp [dot3]; ring); simp [dot3] at u; linarith)
  exact f t h

theorem plane_coords (hp : PlanarFace (insert w S))
    (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ u t : ℝ, w-a = u • (b-a) + t • (c-a) := by
  have vol : SmallLock.volume4 a b c w = 0 := by
    by_contra h
    exact SmallLock.nonplanar4 (mem_insert_of_mem w ha.1) (mem_insert_of_mem w hb.1)
      (mem_insert_of_mem w hc.1) (mem_insert w S) h hp
  exact split_plane (sub_ne_zero.mpr ab.symm) (not_line ha hb hc ab ac bc) vol

theorem positive_weight (pl : PlanarFace S) (cv : Convex ℝ S)
    (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hw : w ∈ S)
    (e : ProperFace S (edge a b)) (off : w ∉ edge a b) :
    ∀ᶠ y in 𝓝 w, ∀ u t : ℝ, y-a = u • (b-a) + t • (c-a) → 0 < t := by
  obtain ⟨z,hz,kz⟩ := normal (sub_ne_zero.mpr ab.symm) (not_line ha hb hc ab ac bc)
  have ident (y : Point) (u t : ℝ) (hy : y-a = u • (b-a) + t • (c-a)) :
      dot3 z (y-a) = t*dot3 z (c-a) := by
    rw [hy]
    simp [dot3] at hz ⊢
    linear_combination u*hz
  obtain ⟨u,t,g⟩ := coordinates pl ha hb hc ab ac bc hw
  have pt := nonnegative cv ha hb hc ab ac bc hw e g
  have h : 0 < t := by
    apply lt_of_le_of_ne pt
    rintro rfl
    rw [zero_smul,add_zero] at g
    have eq : mix3 a b u = w := by
      rw [show mix3 a b u = u • (b-a) + a by ext <;> simp [mix3] <;> ring,← g,sub_add_cancel]
    exact off ⟨u,between ha hb ab u (eq.symm ▸ hw),eq⟩
  have ct : Continuous (fun y => dot3 z (y-a)) := by unfold dot3; fun_prop
  have pos : 0 < dot3 z (w-a) := by rw [ident _ _ _ g]; exact mul_pos h kz
  filter_upwards [ct.continuousAt.eventually (Ioi_mem_nhds pos)] with y hy
  intro i j e
  change 0 < dot3 z (y-a) at hy
  rw [ident _ _ _ e] at hy
  exact pos_of_mul_pos_left hy kz.le

end SurfaceExact.Polygon
