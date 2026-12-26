import SolverSweepJoin
import SolverAxisAtlas

namespace Bridge.Workspace.Param
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open Emit (ones)
open SectionTerms (locus onVector)
noncomputable section

open LeanCanny.ETR Set

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}
    {a b v : ℝ}

def Live (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (v : ℝ)
    (j : Tags (degrees M N g)) :=
  let d := degrees M N g
  let z := route M g d j v
  z ∈ fiber (locus n P) (onVector n h) v ∧ Fits M d g v z ∧ identify M g d v z = j

abbrev Interior (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (v : ℝ) :=
  {j : Tags (degrees M N g) // Live P h M N g v j}

structure Interval (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (a b v : ℝ) : Prop where
  samples : Samples P h M N g
  live : ∀ i, BivarNZ M N (g i)
  regular : Regular (locus n P) (onVector n h) (Ioo a b)
  consistent : Consistent M (degrees M N g) g (Ioo a b)
  gap : TestGap M (degrees M N g) g P h (Ioo a b)
  inside : v ∈ Ioo a b

theorem Atlas.interval (atlas : Atlas P h M N g q) (comp : IsCompact (locus n P))
    (clear : ∀ t ∈ Ioo a b, q.eval t ≠ 0) (hv : v ∈ Ioo a b) :
    Interval P h M N g a b v :=
  ⟨atlas.samples,atlas.live,atlas.regular comp _ isOpen_Ioo clear,
    atlas.consistent _ isOpen_Ioo clear,atlas.legal _ clear,hv⟩

namespace Interval
variable (u : Interval P h M N g a b v)

include u in
theorem following (j : Interior P h M N g v) :
    Section (locus n P) (onVector n h) (Ioo a b) (route M g (degrees M N g) j.val) ∧
    Algebraic (Ioo a b) (route M g (degrees M N g) j.val) := by
  obtain ⟨hz,fit,e⟩ := j.property
  have f := persist u.consistent isPreconnected_Ioo u.gap u.inside hz fit
  have r := follow u.consistent isPreconnected_Ioo u.inside fit
  have alg := algebraic (live_rows u.live) r.2
  rw [e] at f alg
  exact ⟨f,alg⟩

def track (j : Interior P h M N g v) : Track (locus n P) (onVector n h) :=
  (u.following j).1.track (u.following j).2 u.regular.comp u.regular.cont
    (u.inside.1.trans u.inside.2) u.regular

theorem edges (j : Interior P h M N g v) :
    (u.track j).lo = a ∧ (u.track j).hi = b := ⟨rfl,rfl⟩

theorem samples_all : Track.Samples u.track (Ioo a b) v := by
  intro x hx
  obtain ⟨z,hz,fit⟩ := u.samples v x hx
  have eq := (follow u.consistent isPreconnected_Ioo u.inside fit).1
  let j : Interior P h M N g v := ⟨identify M g _ v z,by
    unfold Live
    dsimp only
    rw [eq]
    exact ⟨hz.target_mem,fit,rfl⟩⟩
  have lt := u.inside.1.trans u.inside.2
  refine ⟨j,ite_eq_left lt,?_⟩
  have e : (u.track j).σ v = z :=
    (prolong_eq (u.following j).1.cont u.inside).trans eq
  rw [part,e,connectedComponentIn_eq_image hz.target_mem]
  exact ⟨_,pathComponent_subset_component _ hz.symm.joined_subtype,rfl⟩

end Interval
#print axioms Interval.samples_all

end
end Bridge.Workspace.Param
