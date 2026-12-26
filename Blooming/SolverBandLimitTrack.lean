import SolverBandLimit
import SolverBandLimitSpace
import SolverAxisInterval

namespace Bridge.Workspace.BandLimit
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

open FiniteDrawing.FiniteZero Sweep LeanCanny.ETR Param

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {a b v : ℝ}

theorem route_equation (u : Param.Interval P h M N g a b v)
    (j : Interior P h M N g v) (i : Fin n) (t : ℝ) (ht : t ∈ Ioo a b) :
    Bivariate M (degrees M N g i) (g i) t ((u.track j).σ t i) = 0 := by
  obtain ⟨hz,fit,e⟩ := j.property
  have ok := (follow u.consistent isPreconnected_Ioo u.inside fit).2
  rw [e] at ok
  have same : (u.track j).σ t = route M g (degrees M N g) j.val t :=
    prolong_eq (u.following j).1.cont ht
  rw [same]
  exact ok t ht i

theorem port_equation (u : Param.Interval P h M N g a b v)
    (j : Interior P h M N g v) (i : Fin n) (d : Bool) :
    let t := (u.track j).edge d
    let r := order M (degrees M N g i) (g i) t
    Bivariate (M-r) (degrees M N g i) (table (g i) r) t ((u.track j).port d i) = 0 := by
  let s := u.track j
  let t := s.edge d
  have lt := u.inside.1.trans u.inside.2
  have ends : t = a ∨ t = b := by cases d <;> simp [t,s,Track.edge,u.edges]
  have out : t ∉ Ioo a b := by rcases ends with e|e <;> simp [e]
  have mem : t ∈ Icc a b := s.end_mem d
  have lim : t ∈ closure (Ioo a b) := by rw [closure_Ioo lt.ne]; exact mem
  have c : ContinuousOn s.σ (Icc a b) := s.sec.cont
  have coord : Tendsto (fun x => s.σ x i) (𝓝[Ioo a b] t) (𝓝 (s.σ t i)) :=
    (continuous_apply i).continuousAt.tendsto.comp ((c t mem).mono Ioo_subset_Icc_self).tendsto
  exact one_sided out lim coord (route_equation u j i)

#print axioms port_equation

end
end Bridge.Workspace.BandLimit
