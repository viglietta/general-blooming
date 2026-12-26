import SolverWingRemote
import SolverWingDepth

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Book.Attach
open FreeNet.Distributed.Twelve
open SaddleKin
open FanSample (expose Fits)

structure Station (E : Type) [Fintype E] (n : ℕ) where
  G : Incidence E n
  d : Side
  i : ℕ
  j : ℕ
  k : ℕ
  p : Profile
  r : ℝ
  space : Space r n
  blade : i < n
  index : |(j:ℝ)+1| ≤ 1/r
  endpoint : k = i ∨ k = i+1
  fit : Fits p

namespace Station
variable {E : Type} [Fintype E] {n : ℕ} (s : Station E n)

abbrev C := s.G.track s.space (sign s.d)
def corner := vertex s.C s.d s.r s.k
def tip := expose s.d s.corner

theorem on_support : s.d.plane ((s.i:ℝ)+1) (tangent s.r s.i) (s.r^10)
    (s.C.slope s.i/reach s.r) s.corner := by
  obtain ⟨u,v⟩ := ends_on_plane s.G s.space s.d s.blade
  unfold corner
  rcases s.endpoint with h|h
  · rw [h]; exact u
  rw [h]; exact v

theorem signed_incidence :
    s.tip.x = FanSample.center s.i +
      alpha (tangent s.r s.i) (s.r^10) (s.C.slope s.i/reach s.r)*s.tip.y +
        tangent s.r s.i*s.tip.z := by
  have h := s.on_support
  unfold tip
  cases e : s.d
  · rw [e] at h
    exact h
  rw [e] at h
  simpa only [Side.plane,rightPlane,FanSample.center,expose,mul_neg,sub_eq_add_neg] using h

theorem remote : s.tip.y ≤ 0 ∧ 3/4 ≤ s.r^30*s.tip.z := by
  have p := s.space.pos
  have d : s.k ≤ n := by have := s.blade; have := s.endpoint; omega
  have b : travel s.r (s.C.time s.k) ≤ -(1/s.r^40) := by
    unfold travel Book.Attach.reach
    simpa only [mul_one] using mul_le_mul_of_nonpos_left (times s.C d).1
      (show -(1/s.r^40) ≤ 0 from neg_nonpos.mpr (by positivity))
  have y : s.tip.y = travel s.r (s.C.time s.k) := by
    simp only [tip,corner,vertex]
    generalize s.C.place s.k = a
    generalize travel s.r (s.C.time s.k) = b
    cases s.d <;> rfl
  rw [y]
  exact ⟨b.trans (neg_nonpos.mpr (by positivity)),height s.d s.space.toSmall
    (place_low s.G s.space (sign s.d) s.blade s.endpoint) b⟩

def setup {t Z : ℝ} (ht : s.p.Covers t) (hZ : 0 < Z) : Chart :=
  ⟨s.r,s.i,s.j,s.C.slope s.i/reach s.r,s.p,t,Z,s.tip,s.space.pos,hZ,ht,s.signed_incidence⟩

theorem deep {t Z : ℝ} (ht : s.p.Covers t) (hZ : 0 < Z) :
    1/2 ≤ s.r^30*(s.setup ht hZ).headroom :=
  (s.setup ht hZ).headroom_lower s.fit s.index s.space.toSmall s.remote.1 s.remote.2

theorem positive {t Z : ℝ} (ht : s.p.Covers t) (hZ : 0 < Z) :
    0 < (s.setup ht hZ).headroom :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (s.deep ht hZ))
    (pow_nonneg s.space.pos.le 30)

#print axioms positive
end Station
end TriangleTree.Crossing
