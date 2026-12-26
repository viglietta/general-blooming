import SolverRelayBranch

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set Filter Topology LeanCanny.ETR
open SectionTerms (locus onVector)
open Param
noncomputable section
variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {a b v : ℝ}

theorem closed_interval {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ → Y} (lt : a < b) (cf : ContinuousOn f (Icc a b))
    (cg : ContinuousOn g (Icc a b)) (eq : EqOn f g (Ioo a b)) :
    EqOn f g (Icc a b) := by
  intro t ht
  have m : t ∈ closure (Ioo a b) := by rwa [closure_Ioo lt.ne]
  have : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp m
  have e : f =ᶠ[𝓝[Ioo a b] t] g :=
    eventually_mem_nhdsWithin.mono fun _ hu => eq hu
  exact tendsto_nhds_unique (((cf t ht).mono Ioo_subset_Icc_self).tendsto.congr' e)
    ((cg t ht).mono Ioo_subset_Icc_self).tendsto

theorem realize (u : Param.Interval P h M N g a b v) {z : ℝ → Fin n → ℝ}
    (c : ContinuousOn z (Icc a b)) (legal : z v ∈ fiber (locus n P) (onVector n h) v)
    (fit : ∀ t ∈ Ioo a b, Param.Fits M (degrees M N g) g t (z t)) :
    ∃ j, EqOn (u.byIndex j).σ z (Icc a b) := by
  let d := degrees M N g
  let k := identify M g d v (z v)
  have eq := (follow u.consistent isPreconnected_Ioo u.inside (fit _ u.inside)).1
  let j : Interior P h M N g v := ⟨k,by
    unfold Param.Live
    dsimp only [k,d]
    rw [eq]
    exact ⟨legal,fit _ u.inside,rfl⟩⟩
  refine ⟨interiorEquiv P h M N g v j,?_⟩
  rw [Interval.byIndex,Equiv.symm_apply_apply]
  apply closed_interval (u.inside.1.trans u.inside.2) (u.track j).sec.cont c
  intro t ht
  have same : (u.track j).σ t = route M g d k t :=
    prolong_eq (u.following j).1.cont ht
  rw [same]
  funext i
  have stable : Branch.Stable (d i) (coefficients M g i) (Ioo a b) := u.consistent i
  have along := stable.along isPreconnected_Ioo u.inside
    ((continuousOn_pi.mp c i).mono Ioo_subset_Icc_self) (fun t ht => fit t ht i)
  exact (stable.transport_read isPreconnected_Ioo u.inside (fit v u.inside i) ht).trans
    (along ht).symm

#print axioms realize
end
end Bridge.Workspace.Relay
