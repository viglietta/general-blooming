import SurfaceChart
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Positivity

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def mix (x y : R3) (r : ℝ) : R3 := (1-r) • x + r • y

theorem mix_zero (x y : R3) : mix x y 0 = x := by simp [mix]
theorem mix_one (x y : R3) : mix x y 1 = y := by simp [mix]

def Terminal (K : Set R3) (o p : R3) : Prop :=
  p ∈ K ∧ ∀ v ∈ K, ∀ r ∈ Icc (0:ℝ) 1, mix o v r = p → r = 1

theorem terminal_exists {K : Set R3} (compact : IsCompact K)
    {o p : R3} (hp : p ∈ K) (ne : p ≠ o) :
    ∃ q, Terminal K o q ∧ ∃ t ∈ Icc (0:ℝ) 1, mix o q t = p := by
  let A := {r : ℝ | 1 ≤ r ∧ mix o p r ∈ K}
  have h1 : 1 ∈ A := ⟨le_rfl, by rwa [mix_one]⟩
  obtain ⟨D,hD⟩ := compact.isBounded.subset_closedBall o
  have dn : 0 < ‖p-o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have small : A ⊆ Icc 1 (D / ‖p-o‖) := by
    intro r hr
    refine ⟨hr.1,(le_div_iff₀ dn).mpr ?_⟩
    have e := Metric.mem_closedBall.mp (hD hr.2)
    have m : mix o p r - o = r • (p-o) := by ext <;> simp [mix] <;> ring
    rwa [dist_eq_norm,m,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hr.1)] at e
  have cont : Continuous (mix o p) := by unfold mix; fun_prop
  have ca : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter (compact.isClosed.preimage cont)) small
  obtain ⟨r,hr,high⟩ := ca.exists_isMaxOn ⟨1,h1⟩ (continuous_id.continuousOn)
  have rp := zero_lt_one.trans_le hr.1
  refine ⟨_,⟨hr.2,?_⟩,r⁻¹,⟨(inv_pos.mpr rp).le,inv_le_one_of_one_le₀ hr.1⟩,?_⟩
  · intro v hv t ht eq
    have z : t ≠ 0 := by
      rintro rfl
      rw [mix_zero] at eq
      apply ne
      have a : r • (p-o) = (0:R3) := by
        rw [← sub_eq_zero.mpr eq.symm]
        ext <;> simp [mix] <;> ring
      exact sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left rp.ne')
    have tp := lt_of_le_of_ne ht.1 (Ne.symm z)
    have pq : mix o p (r/t) = v := by
      have v' : v = mix o (mix o p r) t⁻¹ := by
        rw [← eq]
        ext <;> simp [mix] <;> field_simp <;> ring
      rw [v']
      ext <;> simp [mix] <;> field_simp <;> ring
    have mem : r/t ∈ A := ⟨(one_le_div tp).mpr (ht.2.trans hr.1), by rwa [pq]⟩
    have hi : r/t ≤ r := high mem
    exact le_antisymm ht.2 (le_of_mul_le_mul_left (by simpa using (div_le_iff₀ tp).mp hi) rp)
  ext <;> simp [mix] <;> field_simp <;> ring

theorem terminal_order {K : Set R3} {o p q : R3} (hp : Terminal K o p) (hq : q ∈ K)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (e : mix o p t = mix o q s) : t ≤ s := by
  by_contra! lt
  have pt := hs.trans_lt lt
  have v : mix o q (s/t) = p := by
    calc
      _ = mix o (mix o q s) t⁻¹ := by ext <;> simp [mix] <;> field_simp <;> ring
      _ = p := by rw [← e]; ext <;> simp [mix] <;> field_simp <;> ring
  exact ((div_lt_one pt).mpr lt).ne (hp.2 _ hq _ ⟨div_nonneg hs ht, (div_le_one pt).mpr lt.le⟩ v)

theorem ray_inj {o p q : R3} {r : ℝ} (h : 0 < r) (e : mix o p r = mix o q r) : p = q := by
  have l := add_left_cancel (show (1-r) • o + r • p = (1-r) • o + r • q from e)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub,l,sub_self] : r • (p-q) = (0:R3))).resolve_left h.ne')

end SurfaceExact
