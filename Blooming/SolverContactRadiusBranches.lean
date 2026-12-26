import SolverContactRadiusTrim
import SolverContactRadiusPinned
import SolverAxisSection

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
open BoxCut (face)
noncomputable section

abbrev Rows := ℕ → ℕ → ℝ

def Fits {n : ℕ} (M N : ℕ) (g : Fin n → Rows) (t : ℝ) (y : Fin n → ℝ) :=
  ∀ i, Extremum.twoValue N M (g i) t (y i) = 0

def Stable {n : ℕ} (M N : ℕ) (g : Fin n → Rows) (I : Set ℝ) :=
  ∀ i, Branch.Stable (d M N (g i)) (atLevel M (g i)) I

def Joint {k n : ℕ} (le : k ≤ n) (P h : Term) (z : Fin k → ℝ)
    (M N : ℕ) (g : Fin n → Rows) (I : Set ℝ) :=
  ∀ a ∈ I, Extremum.ValueGap
    (fun t v => ∃ y, Fits M N g t y ∧ pinnedCost le P h z t y = v) a

variable {k n M N : ℕ} {g : Fin n → Rows} {P h : Term} {le : k ≤ n} {z : Fin k → ℝ}
    {I : Set ℝ} {v : ℝ} {x : Fin n → ℝ}

theorem transport (stable : Stable M N g I) (conn : IsPreconnected I)
    (hv : v ∈ I) (fit : Fits M N g v x) :
    ∃ γ, ContinuousOn γ I ∧ γ v = x ∧ ∀ t ∈ I, Fits M N g t (γ t) := by
  have root (i : Fin n) : value (d M N (g i)) (atLevel M (g i) v) (x i) = 0 :=
    (trim M N _ _ _).trans (fit i)
  have law (i : Fin n) := (stable i).global_branch conn hv (root i)
  refine ⟨fun t i => Branch.transport (d M N (g i)) (atLevel M (g i)) v (x i) t,
    continuousOn_pi.mpr (fun i => (law i).1),funext fun i => (law i).2.1,?_⟩
  intro t ht i
  rw [← trim]
  exact ((law i).2.2 _ ht).1

theorem persist (stable : Stable M N g I) (conn : IsPreconnected I)
    (joint : Joint le P h z M N g I) (hv : v ∈ I)
    (hx : x ∈ fiber (face (locus n P) le z) (onVector n h) v) (fit : Fits M N g v x) :
    ∃ γ, Section (face (locus n P) le z) (onVector n h) I γ ∧ γ v = x ∧
      ∀ t ∈ I, Fits M N g t (γ t) := by
  obtain ⟨γ,cont,eq,ok⟩ := transport stable conn hv fit
  have first : pinnedCost le P h z v (γ v) = 0 := by
    rw [eq]
    exact (pinned_zero _ _ _ _ _ _).mpr hx
  have all := Extremum.zero_everywhere conn (pinned_continuous le P h z cont)
    joint (fun t ht => ⟨γ t,ok t ht,rfl⟩) hv first
  exact ⟨γ,⟨cont,fun t ht => (pinned_zero _ _ _ _ _ _).mp (all t ht)⟩,eq,ok⟩

theorem section_track {a b : ℝ}
    (live : ∀ i, Live M N (g i)) (stable : Stable M N g (Ioo a b))
    (joint : Joint le P h z M N g (Ioo a b))
    (reg : Regular (face (locus n P) le z) (onVector n h) (Ioo a b))
    (hv : v ∈ Ioo a b)
    (hx : x ∈ fiber (face (locus n P) le z) (onVector n h) v) (fit : Fits M N g v x) :
    ∃ u : Track (face (locus n P) le z) (onVector n h),
      u.lo = a ∧ u.hi = b ∧ u.σ v = x ∧ ∀ t ∈ Ioo a b, Fits M N g t (u.σ t) := by
  obtain ⟨γ,sec,eq,ok⟩ := persist stable isPreconnected_Ioo joint hv hx fit
  have alg : Algebraic (Ioo a b) γ :=
    fun i => ⟨N,M,g i,live i,fun t ht => ok t ht i⟩
  have ab := hv.1.trans hv.2
  have same := sec.track_eq alg reg.comp reg.cont ab reg
  refine ⟨sec.track alg reg.comp reg.cont ab reg,rfl,rfl,(same hv).trans eq,?_⟩
  intro t ht
  rw [same ht]
  exact ok t ht

#print axioms section_track
end
end Bridge.Workspace.Triangular.LocalAxis
