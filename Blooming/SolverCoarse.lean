import SolverBandFill

namespace Bridge.Workspace.Relay.Coarse
open FiniteDrawing.FiniteZero Thom Sweep Set SingleCut
noncomputable section
variable {E J : Type} [MetricSpace E] {K : Set E} {h : E → ℝ}
    {q : Poly} {f : J → Track K h}

def CutSamples (K : Set E) (h : E → ℝ) :=
  ∀ v, ∃ S : Set E, S.Finite ∧ S ⊆ fiber K h v ∧ ∀ x ∈ fiber K h v,
    ∃ y ∈ S, x ∈ connectedComponentIn (fiber K h v) y

def Aligned (q : Poly) (f : J → Track K h) := ∀ j, ∃ b : Band q, b.Fits (f j)
def Sampling (q : Poly) (f : J → Track K h) :=
  ∀ b : Band q, b.lo < b.hi → ∃ v ∈ b.levels, Track.Samples f b.levels v

theorem fill (nz : q ≠ 0) (single : CutSamples K h)
    (onB : Aligned q f) (onI : Sampling q f) :
    ∃ (L : Type) (_ : Finite L) (u : J ⊕ L → Track K h),
      (∀ j, u (.inl j) = f j) ∧ (∀ l, (u (.inr l)).lo = (u (.inr l)).hi) ∧
      Aligned q u ∧ ∀ b : Band q, ∃ v ∈ b.levels, Track.Samples u b.levels v := by
  classical
  let Y := {v : ℝ // q.eval v = 0}
  have : Finite Y := (Band.roots nz).1
  choose S fin sub hit using single
  have (v : ℝ) : Finite (S v) := fin v
  let L := (y : Y) × (S y.val)
  let r := fun l : L => Track.single h (sub _ l.2.property).1
  have level (l : L) : (r l).lo = l.1.val ∧ (r l).hi = l.1.val :=
    ⟨(sub _ l.2.property).2,(sub _ l.2.property).2⟩
  let u := Sum.elim f r
  refine ⟨L,inferInstance,u,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · rintro (j|l)
    · exact onB j
    · exact ⟨Band.cut l.1.property,level l⟩
  intro b
  rcases b.le.eq_or_lt with e|lt
  · have levels : b.levels = {b.lo} := by simp [Band.levels,e]
    refine ⟨b.lo,by simp [levels],?_⟩
    intro x hx
    obtain ⟨y,hy,joined⟩ := hit b.lo x hx
    let l : L := ⟨⟨b.lo,b.lo_root⟩,y,hy⟩
    have fit : b.Fits (u (.inr l)) := ⟨(level l).1,(level l).2.trans e⟩
    exact ⟨.inr l,fit.level_eq,joined⟩
  · obtain ⟨v,hv,meet⟩ := onI b lt
    refine ⟨v,hv,fun x hx => ?_⟩
    obtain ⟨j,eq,p⟩ := meet x hx
    exact ⟨.inl j,eq,p⟩

theorem graph [Finite J] (nz : q ≠ 0) (comp : IsCompact K) (cont : ContinuousOn h K)
    (single : CutSamples K h) (reg : RegularAway K h q)
    (onB : Aligned q f) (onI : Sampling q f)
    {i j : J} {x y : E} (hx : x ∈ (f i).piece) (hy : y ∈ (f j).piece)
    (connected : y ∈ connectedComponentIn K x) : Reach (fun a b => Track.Meet (f a) (f b)) i j := by
  obtain ⟨L,fin,u,left,right,fit,hit⟩ := fill nz single onB onI
  have h1 : x ∈ (u (.inl i)).piece := by rwa [left]
  have h2 : y ∈ (u (.inl j)).piece := by rwa [left]
  have align (a b) : Track.Aligned (u a) (u b) := by
    obtain ⟨_,l⟩ := fit a
    obtain ⟨_,r⟩ := fit b
    exact l.aligned r
  have e := (Track.graph comp cont align (Band.sampled nz comp cont reg hit).cover h1 h2).mp connected
  simpa only [left] using (Track.prune_right (g:=u) (i:=i) (j:=j) right).mp e

#print axioms graph
end
end Bridge.Workspace.Relay.Coarse
