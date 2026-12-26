import SolverBandsCover

namespace FiniteDrawing.FiniteZero.Sweep.Band
open Set Thom SingleCut
noncomputable section

variable {q : Poly} {X : Type} [MetricSpace X] {K : Set X} {h : X → ℝ}
  {J : Type} {f : J → Track K h} {a b : Band q} {u v : Track K h}

def Fits (b : Band q) (u : Track K h) := u.lo = b.lo ∧ u.hi = b.hi

def track (b : Band q) (reg : RegularAway K h q) {σ : ℝ → X}
    (sec : Section K h (Icc b.lo b.hi) σ) : Track K h :=
  ⟨b.lo,b.hi,b.le,σ,sec,fun lt => reg b.lo b.hi lt b.clear⟩

theorem fits_track (b : Band q) (reg : RegularAway K h q) {σ : ℝ → X}
    (sec : Section K h (Icc b.lo b.hi) σ) : b.Fits (b.track reg sec) := ⟨rfl,rfl⟩

theorem Fits.level_eq (hu : a.Fits u) : u.levels = a.levels := by
  simp only [Track.levels,levels,hu.1,hu.2]

theorem Fits.aligned (hu : a.Fits u) (hv : b.Fits v) : Track.Aligned u v := by
  simp only [Track.Aligned,hu.1,hu.2,hv.1,hv.2]
  exact (Band.aligned a b).imp_left (fun eq => by simp [eq])

theorem sampled (nz : q ≠ 0) (comp : IsCompact K) (cont : ContinuousOn h K)
    (reg : RegularAway K h q)
    (samples : ∀ b : Band q, ∃ t ∈ b.levels, Track.Samples f b.levels t) :
    Track.Sampled f := by
  intro x hx
  obtain ⟨b,mem⟩ := Band.cover nz comp cont reg hx
  exact ⟨b.levels,mem,b.connected.isPreconnected,b.regular reg mem,samples b⟩

theorem polynomial_graph {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}
    {t : (ι → ℝ) → ℝ} [Finite J] {g : J → Track {x | P x = 0} t}
    (nz : q ≠ 0) (hp : Degree d P) (comp : IsCompact {x | P x = 0})
    (cont : ContinuousOn t {x | P x = 0}) (reg : RegularAway {x | P x = 0} t q)
    (fit : ∀ j, ∃ b : Band q, b.Fits (g j))
    (samples : ∀ b : Band q, ∃ a ∈ b.levels, Track.Samples g b.levels a)
    {i j : J} {x y : ι → ℝ} (hx : x ∈ (g i).piece) (hy : y ∈ (g j).piece) :
    JoinedIn {z | P z = 0} x y ↔ Reach (fun a b => Track.Meet (g a) (g b)) i j := by
  refine Track.polynomial_graph hp comp cont ?_ (sampled nz comp cont reg samples) hx hy
  intro a b
  obtain ⟨_,ha⟩ := fit a
  obtain ⟨_,hb⟩ := fit b
  exact ha.aligned hb

end
#print axioms polynomial_graph
end FiniteDrawing.FiniteZero.Sweep.Band
