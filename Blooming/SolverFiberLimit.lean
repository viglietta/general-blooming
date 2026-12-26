import SolverFinite
import SolverRefine

namespace FiniteDrawing.FiniteZero
open Signs Set Filter Topology

namespace Fiber
variable {Y : Type} [MetricSpace Y] {R : Set (ℝ × Y)}
  (pos : ∀ p ∈ R, 0 < p.1)
  (few : ∀ (x : Y) (r : ℝ), 0 < r → Few (R ∩ Prod.snd ⁻¹' Metric.closedBall x r))

include pos few in
theorem eventual_hit {x : Y} (hx : ((0 : ℝ),x) ∈ closure R) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y ∈ Metric.closedBall x r, (ε,y) ∈ R := by
  let B := R ∩ Prod.snd ⁻¹' Metric.closedBall x r
  have near : ((0 : ℝ),x) ∈ closure (id '' (univ ∩ B)) := by
    rw [univ_inter,image_id]
    apply closure_mono (inter_subset_inter_right R (preimage_mono Metric.ball_subset_closedBall))
    exact (Metric.isOpen_ball.preimage continuous_snd).closure_inter ⟨hx,Metric.mem_ball_self hr⟩
  obtain ⟨a,⟨_,ha⟩,cl⟩ := select_piece near (few x r hr)
  rw [univ_inter,image_id] at cl
  have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a.1 :=
    (gt_mem_nhds (pos a ha.1)).filter_mono nhdsWithin_le_nhds
  have lo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  filter_upwards [lo,hi] with ε he eh
  have op : IsOpen {p : ℝ × Y | p.1 < ε} := isOpen_lt continuous_fst continuous_const
  obtain ⟨b,hb,hp⟩ := mem_closure_iff_nhds.mp cl _ (op.mem_nhds he)
  have c := (isPathConnected_pathComponentIn ha).isConnected.isPreconnected
  have e : ε ∈ Prod.fst '' pathComponentIn B a :=
    c.intermediate_value hp (mem_pathComponentIn_self ha) continuous_fst.continuousOn
      ⟨le_of_lt hb,eh.le⟩
  obtain ⟨⟨t,y⟩,h,eq⟩ := e
  change t = ε at eq
  subst t
  exact ⟨y,(pathComponentIn_subset h).2,(pathComponentIn_subset h).1⟩

variable {A : Type} [Finite A]

theorem radius (x : A → Y) (inj : Function.Injective x) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2*r < Dist.dist (x i) (x j) := by
  have p : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  refine (p.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)).exists
  by_cases h : i = j
  · exact Eventually.of_forall fun _ ne => (ne h).elim
  have u : 0 < Dist.dist (x i) (x j) / 2 := half_pos (dist_pos.mpr (inj.ne h))
  filter_upwards [(gt_mem_nhds u).filter_mono nhdsWithin_le_nhds] with r hr _
  linarith only [hr]

include pos few in
theorem common (x : A → Y) (inj : Function.Injective x)
    (hx : ∀ a, ((0 : ℝ),x a) ∈ closure R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : A → Y, Function.Injective y ∧ ∀ a, (ε,y a) ∈ R := by
  obtain ⟨r,hr,sep⟩ := radius x inj
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ∃ y ∈ Metric.closedBall (x a) r, (ε,y) ∈ R :=
    eventually_all.mpr fun a => eventual_hit pos few (hx a) hr
  apply h.mono
  intro ε he
  choose y mem good using he
  refine ⟨y,?_,good⟩
  intro i j eq
  by_contra ne
  have a := Metric.mem_closedBall.mp (mem i)
  have b := Metric.mem_closedBall.mp (mem j)
  rw [dist_comm] at a
  rw [← eq] at b
  have e := (dist_triangle (x i) (y i) (x j)).trans (add_le_add a b)
  rw [← two_mul] at e
  exact (sep i j ne).not_ge e
end Fiber

theorem limit_bound {ι : Type} [Fintype ι] {R : Set (ℝ × (ι → ℝ))} {N : ℕ}
    (pos : ∀ p ∈ R, 0 < p.1)
    (few : ∀ (x : ι → ℝ) (r : ℝ), 0 < r → Few (R ∩ Prod.snd ⁻¹' Metric.closedBall x r))
    (bound : ∀ ε : ℝ, 0 < ε → ∀ {A : Type} [Fintype A] (x : A → ι → ℝ),
      Function.Injective x → (∀ a, (ε,x a) ∈ R) → Fintype.card A ≤ N) :
    {x : ι → ℝ | ((0 : ℝ),x) ∈ closure R}.Finite ∧
      {x : ι → ℝ | ((0 : ℝ),x) ∈ closure R}.ncard ≤ N := by
  let S := {x : ι → ℝ | ((0 : ℝ),x) ∈ closure R}
  have lim {A : Type} [Fintype A] (g : A → S) (inj : Function.Injective g) :
      Fintype.card A ≤ N := by
    have p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    obtain ⟨ε,hε,y,hy,h⟩ := (p.and (Fiber.common pos few (fun a => (g a).val)
      (Subtype.val_injective.comp inj) (fun a => (g a).property))).exists
    exact bound ε hε y hy h
  have fin : S.Finite := by
    by_contra h
    let g := Set.Infinite.natEmbedding S h
    have b := lim (fun i : Fin (N+1) => g i.val) (fun _ _ e => Fin.ext (g.injective e))
    rw [Fintype.card_fin] at b
    exact Nat.not_succ_le_self N b
  let := fin.fintype
  exact ⟨fin,by rw [← Set.fintypeCard_eq_ncard]; exact lim id Function.injective_id⟩

#print axioms Fiber.eventual_hit
#print axioms Fiber.common
#print axioms limit_bound
end FiniteDrawing.FiniteZero
