import WeldFaces
import GateInside

noncomputable section
namespace Welded
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open SurfaceExact.Polygon
open scoped Classical
open Set Relation Filter Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

namespace LocalPlane

variable {S T : Set Point} {a b c p : Point}

theorem subset (pl : PlanarFace S) (sub : T ⊆ S) : PlanarFace T := by
  obtain ⟨P,Q,n,k⟩ := pl
  exact ⟨P,Q,n,fun w h => k w (sub h)⟩

theorem inside_mono (h : Inside S p) (sub : S ⊆ T) : Inside T p := by
  obtain ⟨ε,u,k⟩ := h
  exact ⟨ε,u,fun w hw pl => sub (k w hw (subset pl (insert_subset_insert sub)))⟩

theorem inside_eventually : Inside S p ↔ ∀ᶠ w in 𝓝 p, PlanarFace (insert w S) → w ∈ S :=
  Metric.eventually_nhds_iff.symm

theorem inside_open (h : Inside S p) : ∀ᶠ w in 𝓝 p, Inside S w := by
  have ev := inside_eventually.mp h
  exact ev.eventually_nhds.mono fun _ g => inside_eventually.mpr g

theorem near_mix {P : Point → Prop} (ev : ∀ᶠ w in 𝓝 p, P w) (a : Point) :
    ∃ t ∈ Ioo (0:ℝ) 1, P (mix3 p a t) := by
  have ct : Continuous (mix3 p a) := by unfold mix3; fun_prop
  have k : ∀ᶠ t in 𝓝 (0:ℝ), P (mix3 p a t) :=
    (ct.continuousAt (x := 0)).eventually (by simpa [mix3] using ev)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,a,b,c⟩ := (pos.and (((eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).and k).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨t,⟨a,b⟩,c⟩

theorem near_bound (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {r : ℝ} (hr : 0 < r) (e : mix3 a b r = p) :
    ∀ᶠ w in 𝓝 p, ∀ u v : ℝ, w-a = u • (b-a) + v • (c-a) → 0 < u := by
  obtain ⟨z,k,l⟩ := normal (sub_ne_zero.mpr ac.symm) (not_line ha hc hb ac ab bc.symm)
  have ct : Continuous (fun w => dot3 z (w-a)) := by unfold dot3; fun_prop
  have pos : 0 < dot3 z (p-a) := by
    rw [←e,show dot3 z (mix3 a b r-a) = r*dot3 z (b-a) by simp [mix3,dot3]; ring]
    exact mul_pos hr l
  filter_upwards [ct.continuousAt.eventually (Ioi_mem_nhds pos)] with w hw
  intro u v g
  change 0 < dot3 z (w-a) at hw
  rw [g,show dot3 z (u • (b-a) + v • (c-a)) = u*dot3 z (b-a) by
    simp [dot3] at k ⊢; linear_combination v*k] at hw
  exact pos_of_mul_pos_left hw l.le

theorem in_triangle (cv : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (lim : u+v < 1)
    (e : p-a = u • (b-a) + v • (c-a)) : p ∈ S := by
  have s := add_pos_of_pos_of_nonneg hu hv
  have h : v/(u+v) ∈ UnitRange :=
    ⟨div_nonneg hv s.le,(div_le_one s).mpr (by linarith)⟩
  have k : p = mix3 a (mix3 b c (v/(u+v))) (u+v) := by
    rw [sub_eq_iff_eq_add.mp e]
    ext <;> simp [mix3] <;> field_simp <;> ring
  rw [k]
  exact mix_in cv ha (mix_in cv hb hc h) ⟨s.le,lim.le⟩

theorem near_half (cv : Convex ℝ S) (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (e : mix3 a b r = p)
    {z : Point} (hz : dot3 z (b-a) = 0) (kz : 0 < dot3 z (c-a)) :
    ∀ᶠ w in 𝓝 p, PlanarFace (insert w S) → 0 ≤ dot3 z (w-a) → w ∈ S := by
  have e' : mix3 b a (1-r) = p := by rw [← e]; ext <;> simp [mix3] <;> ring
  filter_upwards [near_bound ha hb hc ab ac bc hr.1 e,
    near_bound hb ha hc ab.symm bc ac (sub_pos.mpr hr.2) e'] with w l m
  intro pl k
  obtain ⟨u,v,g⟩ := plane_coords pl ha hb hc ab ac bc
  have lt := m (1-u-v) v (by rw [sub_eq_iff_eq_add.mp g]; ext <;> simp <;> ring)
  rw [g,show dot3 z (u • (b-a) + v • (c-a)) = v*dot3 z (c-a) by
    simp [dot3] at hz ⊢; linear_combination u*hz] at k
  exact in_triangle cv ha.1 hb.1 hc.1 (l u v g)
    (nonneg_of_mul_nonneg_left k kz) (by linarith) g

end LocalPlane
end Welded
