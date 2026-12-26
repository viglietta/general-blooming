import SolverFanShift
import SolverFanFamily
import SolverWingEnergy

noncomputable section
namespace TriangleTree.Blade
open Crossing Scale
variable {m : ℕ} {T r u w : ℝ}

def Pose.signal (P : Pose m) (T r : ℝ) (i : Fin (m+1)) :=
  P.rays.fan.energy T i.val / r^44

theorem Moving.signal {U : Type} [TopologicalSpace U] {P : U → Pose m}
    (h : Moving P) (T r : ℝ) (i : Fin (m+1)) :
    Continuous fun x => (P x).signal T r i :=
  (h.energy T i.val).div_const _

theorem Pose.signal_last (P : Pose m) (T r : ℝ) :
    P.signal T r (Fin.last m) = P.cost T (r^44) := rfl

theorem Pose.signal_bounds (P : Pose m) (t : 0 ≤ T) (h : P.cost T (r^44) ≤ 10000)
    (i : Fin (m+1)) : 0 ≤ P.signal T r i ∧ P.signal T r i ≤ 10000 := by
  have v : 0 ≤ r^44 := by positivity
  exact ⟨div_nonneg (P.rays.fan.energy_pos t _) v,
    (div_le_div_of_nonneg_right
      (P.rays.fan.energy_mono t (Nat.le_of_lt_succ i.isLt)) v).trans h⟩

theorem Pose.to_station (P : Pose m) (p : 0 < r) (T u w : ℝ) (i : Fin m) :
    P.loss T u w i =
      Station.energy r u w (P.signal T r i.castSucc) (P.signal T r i.succ) := by
  have k (j : Fin (m+1)) : (u * P.signal T r j) * r^44 = P.prefix T u j := by
    rw [signal,mul_assoc,div_mul_cancel₀ _ (pow_pos p 44).ne']
    rfl
  rw [Station.energy,mean,add_mul,mul_assoc (1-w),mul_assoc w,k,k]
  rfl

theorem Pose.station_bounds (P : Pose m) (p : 0 < r) (t : 0 ≤ T) (l : 0 ≤ u)
    (h : u ≤ 2) (a : 0 ≤ w) (b : w ≤ 1)
    (e : P.cost T (r^44) ≤ 10000) (i : Fin m) :
    0 ≤ P.loss T u w i ∧ P.loss T u w i ≤ 20000*r^44 := by
  obtain ⟨c,d⟩ := P.signal_bounds t e i.castSucc
  obtain ⟨f,g⟩ := P.signal_bounds t e i.succ
  rw [P.to_station p]
  exact Station.energy_bounds l h a b c d f g

#print axioms Pose.to_station
end TriangleTree.Blade
