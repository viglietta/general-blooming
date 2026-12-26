import SolverBandDecision

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

namespace Interval
variable {a b v w : ℝ} (u : Interval P h M N g a b v)

include u in
theorem live_at (hw : w ∈ Ioo a b) {j : Tags (degrees M N g)} (hj : Live P h M N g v j) :
    Live P h M N g w j := by
  let d := degrees M N g
  let f := coefficients M g
  let z := route M g d j
  obtain ⟨hz,fit,eq⟩ := hj
  have sec := persist u.consistent isPreconnected_Ioo u.gap u.inside hz fit
  rw [eq] at sec
  have occ (i : Fin n) : occupied (d i) (f i w) (Thom.modulus (d i) (f i w)) (j i).val := by
    have lab : label (d i) (f i v) (Thom.modulus (d i) (f i v)) (z v i) = (j i).val :=
      congrArg (fun k => (k i).val) eq
    have occV : occupied (d i) (f i v) (Thom.modulus (d i) (f i v)) (j i).val :=
      ⟨_,fit i,lab⟩
    have stable : Branch.Stable (d i) (f i) (Ioo a b) := u.consistent i
    rw [← stable.modulus_eq isPreconnected_Ioo u.inside hw]
    exact (stable.occupied_iff isPreconnected_Ioo u.inside hw _ _).mp occV
  exact ⟨sec.mem w hw,fun i => (rootAt_spec (occ i)).1,
    funext fun i => Fin.ext (rootAt_spec (occ i)).2⟩

include u in
theorem tags_eq (hw : w ∈ Ioo a b) :
    usedTags P h M N g v = usedTags P h M N g w := by
  let r : Interval P h M N g a b w := {u with inside := hw}
  ext j
  exact and_congr ⟨u.live_at hw,r.live_at u.inside⟩ Iff.rfl

private theorem track_ext {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ}
    (r s : Track K t) (lo : r.lo = s.lo) (hi : r.hi = s.hi) (eq : r.σ = s.σ) : r = s := by
  cases r
  cases s
  congr

theorem track_σ (j : Interior P h M N g v) :
    (u.track j).σ = prolong a b (route M g (degrees M N g) j.val) := rfl

theorem byIndex_σ (j : usedTags P h M N g v) :
    (u.byIndex j).σ = prolong a b (route M g (degrees M N g) (unpackTag M N g j.val.val)) := by
  rw [byIndex,track_σ]
  have eq : ((interiorEquiv P h M N g v).symm j).val = unpackTag M N g j.val.val := rfl
  exact congrArg (fun l => prolong a b (route M g (degrees M N g) l)) eq

theorem byIndex_eq (r : Interval P h M N g a b w)
    {j : usedTags P h M N g v} {k : usedTags P h M N g w} (eq : j.val = k.val) :
    u.byIndex j = r.byIndex k := by
  apply track_ext _ _ ((u.indexed_edges j).1.trans (r.indexed_edges k).1.symm)
    ((u.indexed_edges j).2.trans (r.indexed_edges k).2.symm)
  rw [byIndex_σ,byIndex_σ,eq]

end Interval

theorem Atlas.usedTags_eq (u : Atlas P h M N g q) (comp : IsCompact (locus n P))
    (b : Span q) {v : ℝ} (hv : v ∈ Ioo b.val.lo b.val.hi) :
    usedTags P h M N g v = usedTags P h M N g (mid b) :=
  ((u.piece comp b).tags_eq hv).symm

end
#print axioms Atlas.usedTags_eq
end Bridge.Workspace.Param
