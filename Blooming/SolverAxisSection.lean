import SolverAxisTrack

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M : ℕ} {d : Fin n → ℕ} {g : Fin n → Polar.Table} {I : Set ℝ} {a b : ℝ}

variable {P h : LeanCanny.ETR.Term}

def TestGap (M : ℕ) (d : Fin n → ℕ) (g : Fin n → Polar.Table)
    (P h : LeanCanny.ETR.Term) (I : Set ℝ) :=
  ∀ a ∈ I, Extremum.ValueGap (fun t v => ∃ z, Fits M d g t z ∧ sliceCost n P h t z = v) a

theorem persist (ok : Consistent M d g I) (conn : IsPreconnected I)
    (gap : TestGap M d g P h I) (ha : a ∈ I) {z : Fin n → ℝ}
    (hz : z ∈ fiber (locus n P) (onVector n h) a) (fit : Fits M d g a z) :
    Section (locus n P) (onVector n h) I (route M g d (identify M g d a z)) := by
  let γ := route M g d (identify M g d a z)
  have c : ContinuousOn γ I := route_cont ok conn _
  obtain ⟨eq,roots⟩ := follow ok conn ha fit
  have ct (f : LeanCanny.ETR.Term) := (SectionTerms.degree n f).continuous.comp_continuousOn c
  have cf : ContinuousOn (fun t => sliceCost n P h t (γ t)) I :=
    ((ct P).pow _).add (((ct h).sub continuousOn_id).pow _)
  have first : sliceCost n P h a (γ a) = 0 := by
    rw [show γ a = z from eq]
    rwa [← slice_zero] at hz
  have all := Extremum.zero_everywhere conn cf gap
    (fun t ht => ⟨γ t,roots t ht,rfl⟩) ha first
  refine ⟨c,fun t ht => ?_⟩
  rw [← slice_zero]
  exact all t ht

theorem tracks (nz : ∀ i, BivarNZ M (d i) (g i))
    (ok : Consistent M d g (Ioo a b)) (gap : TestGap M d g P h (Ioo a b))
    (reg : Regular (locus n P) (onVector n h) (Ioo a b)) {v : ℝ} (hv : v ∈ Ioo a b)
    {z : Fin n → ℝ} (hz : z ∈ fiber (locus n P) (onVector n h) v) (fit : Fits M d g v z) :
    ∃ σ : Track (locus n P) (onVector n h), σ.levels = Ioo a b ∧ σ.σ v = z ∧
      EqOn σ.σ (route M g d (identify M g d v z)) (Ioo a b) := by
  have ab := hv.1.trans hv.2
  have sec := persist ok isPreconnected_Ioo gap hv hz fit
  obtain ⟨eq,roots⟩ := follow ok isPreconnected_Ioo hv fit
  have alg := algebraic nz roots
  have e := sec.track_eq alg reg.comp reg.cont ab reg
  exact ⟨_,sec.track_levels alg reg.comp reg.cont ab reg,(e hv).trans eq,e⟩

#print axioms tracks

end
end Bridge.Workspace.Param
