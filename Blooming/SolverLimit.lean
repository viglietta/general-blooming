import SolverApprox
import Mathlib.Analysis.SpecificLimits.Basic

namespace FiniteDrawing.FiniteZero
open Set Filter Topology
open scoped unitInterval

variable {X : Type} [MetricSpace X] {S C : Set X} {x y : X}

theorem chain_limit [CompleteSpace X] (closed : IsClosed S)
    (r : ℕ → ℝ) (pos : ∀ n, 0 < r n) (half : ∀ n, r (n+1) = r n / 2)
    (lim : Tendsto r atTop (𝓝 0)) (p : ℕ → Path x y) (hp : ∀ n, Approx S (r n) (p n))
    (step : ∀ n t, Dist.dist (p n t) (p (n+1) t) ≤ 3 * r n) :
    JoinedIn S x y := by
  have gap (t : I) (n m : ℕ) (h : n ≤ m) :
      Dist.dist (p n t) (p m t) ≤ 6 * (r n - r m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih => linarith [dist_triangle (p n t) (p m t) (p (m+1) t), step m t, half m]
  have bound (t : I) (n m : ℕ) (h : n ≤ m) :
      Dist.dist (p n t) (p m t) ≤ 6 * r n := by linarith [gap t n m h, pos m]
  have lim' : Tendsto (fun n => 6 * r n) atTop (𝓝 0) := by
    simpa using lim.const_mul (6 : ℝ)
  have ex (t : I) : ∃ z : X, Tendsto (fun n => p n t) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ (bound t) lim')
  choose q hq using ex
  have err (n : ℕ) (t : I) : Dist.dist (q t) (p n t) ≤ 6 * r n := by
    rw [dist_comm]
    exact le_of_tendsto (tendsto_const_nhds.dist (hq t))
      ((eventually_ge_atTop n).mono fun m hm => bound t n m hm)
  have uni : TendstoUniformly (fun n t => p n t) q atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact (lim'.eventually (gt_mem_nhds hε)).mono fun n hn t => lt_of_le_of_lt (err n t) hn
  have cont : Continuous q :=
    uni.continuous (Eventually.frequently (Eventually.of_forall fun n => (p n).continuous))
  have src : q 0 = x := tendsto_nhds_unique (hq 0) (by simp)
  have tgt : q 1 = y := tendsto_nhds_unique (hq 1) (by simp)
  refine ⟨⟨⟨q,cont⟩,src,tgt⟩,fun t => ?_⟩
  change q t ∈ S
  rw [← closed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε / 7 by linarith))).exists
  change r n < ε / 7 at hn
  obtain ⟨z,hz,d⟩ := (hp n).near t
  exact ⟨z,hz,by linarith [err n t,dist_triangle (q t) (p n t) z]⟩

theorem mesh_join [CompleteSpace X] (closed : IsClosed S) (arcs : ShortArcs X)
    (all : ∀ δ : ℝ, 0 < δ → Mesh S δ) (sub : C ⊆ S) (conn : IsPreconnected C)
    (hx : x ∈ C) (hy : y ∈ C) : JoinedIn S x y := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have pos : ∀ n, 0 < r n := fun _ => pow_pos (by norm_num) _
  have half : ∀ n, r (n+1) = r n / 2 := by
    intro n
    simp [r,pow_succ,div_eq_mul_inv,mul_comm]
  have lim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let A (n : ℕ) := {p : Path x y // Approx S (r n) p}
  have next (n : ℕ) (p : A n) :
      ∃ q : A (n+1), ∀ t, Dist.dist (p.val t) (q.val t) ≤ 3 * r n := by
    obtain ⟨q,hq,near⟩ := p.property.refinePath arcs (all _ (half n ▸ pos (n+1)))
    exact ⟨⟨q,by rw [half]; exact hq⟩,near⟩
  choose update close using next
  obtain ⟨p,hp,_⟩ := (all _ (pos 0)).chain arcs sub conn hx hy (fun _ => True)
    (fun _ _ _ _ => trivial)
  let seq : ∀ n, A n := Nat.rec (motive := A) ⟨p,hp⟩ update
  exact chain_limit closed r pos half lim (fun n => (seq n).val)
    (fun n => (seq n).property) (fun n => close n (seq n))

#print axioms mesh_join
end FiniteDrawing.FiniteZero
