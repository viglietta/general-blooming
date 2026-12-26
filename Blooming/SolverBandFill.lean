import SolverSectionCuts
import SolverPrune
import SolverBandsGraph
import SolverAxisPoint

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open SectionTerms (locus onVector)
noncomputable section

variable {n : ℕ} {P h : Term} {q : Poly} {J : Type}
  {f : J → Track (locus n P) (onVector n h)}

def OnBands (q : Poly) (f : J → Track (locus n P) (onVector n h)) :=
  ∀ j, ∃ b : Band q, b.Fits (f j)

def OnIntervals (q : Poly) (f : J → Track (locus n P) (onVector n h)) :=
  ∀ b : Band q, b.lo < b.hi → ∃ v ∈ b.levels, Track.Samples f b.levels v

theorem complete_cuts (nz : q ≠ 0) (onB : OnBands q f) (onI : OnIntervals q f) :
    ∃ (L : Type) (_ : Finite L) (u : J ⊕ L → Track (locus n P) (onVector n h)),
      (∀ j, u (.inl j) = f j) ∧ (∀ l, (u (.inr l)).lo = (u (.inr l)).hi) ∧
      OnBands q u ∧ ∀ b : Band q, ∃ v ∈ b.levels, Track.Samples u b.levels v := by
  classical
  let Y := {v : ℝ // q.eval v = 0}
  have : Finite Y := (Band.roots nz).1
  choose S r eq cover using AxisPoint.sharp_tracks n P h
  let L := (y : Y) × (S y.val)
  let u := Sum.elim f (fun l : L => r l.1.val l.2)
  refine ⟨L,inferInstance,u,fun _ => rfl,fun l => (eq _ l.2).1.trans (eq _ l.2).2.symm,?_,?_⟩
  · rintro (j|l)
    · exact onB j
    · exact ⟨Band.cut l.1.property,eq _ l.2⟩
  intro b
  rcases b.le.eq_or_lt with e|lt
  · have levels : b.levels = {b.lo} := by simp [Band.levels,e]
    refine ⟨b.lo,by simp [levels],?_⟩
    intro x hx
    obtain ⟨j,_,joined⟩ := cover b.lo x hx
    let l : L := ⟨⟨b.lo,b.lo_root⟩,j⟩
    have fit : b.Fits (u (.inr l)) := ⟨(eq _ j).1,(eq _ j).2.trans e⟩
    refine ⟨.inr l,fit.level_eq,?_⟩
    change x ∈ part _ _ (r b.lo j).σ b.lo
    rw [part,connectedComponentIn_eq_image joined.source_mem]
    exact ⟨_,pathComponent_subset_component _ joined.joined_subtype,rfl⟩
  · obtain ⟨v,hv,hit⟩ := onI b lt
    refine ⟨v,hv,fun x hx => ?_⟩
    obtain ⟨j,level,p⟩ := hit x hx
    exact ⟨.inl j,level,p⟩

theorem open_graph [Finite J] (nz : q ≠ 0) (comp : IsCompact (locus n P))
    (reg : RegularAway (locus n P) (onVector n h) q)
    (onB : OnBands q f) (onI : OnIntervals q f)
    {i j : J} {x y : Fin n → ℝ} (hx : x ∈ (f i).piece) (hy : y ∈ (f j).piece) :
    JoinedIn (locus n P) x y ↔ SingleCut.Reach (fun a b => Track.Meet (f a) (f b)) i j := by
  obtain ⟨L,fin,u,left,right,fit,hit⟩ := complete_cuts nz onB onI
  have h1 : x ∈ (u (.inl i)).piece := by rwa [left]
  have h2 : y ∈ (u (.inl j)).piece := by rwa [left]
  have e := Band.polynomial_graph nz (SectionTerms.degree n P) comp
    (SectionTerms.degree n h).continuous.continuousOn reg fit hit h1 h2
  refine e.trans ?_
  exact (Track.prune_right (g:=u) (i:=i) (j:=j) right).trans (by simp only [left])

#print axioms complete_cuts
#print axioms open_graph

end
end Bridge.Workspace.Param
