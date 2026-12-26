import SolverNearCut
import SolverBandLimitTrack
import SolverAxisSelect

namespace Bridge.Workspace.PortChoice
open Complexity FiniteDrawing.FiniteZero Thom Set Param
open scoped Classical
noncomputable section

def separator (p : Poly) (b : ℝ) :=
  (BandSample.refinePoly p).eval b = 0 ∧ p.eval b ≠ 0

def agrees (p : Poly) (w y : ℝ) :=
  ¬ ∃ b, (BandSample.refinePoly p).eval b = 0 ∧
    (p.eval b ≠ 0 ∧ ¬ ((w < b) ↔ (y < b)))

variable {p q : Poly} {a v l r w y : ℝ}

theorem unique (nz : p ≠ 0) (root : p.eval w = 0) (candidate : p.eval y = 0) :
    agrees p w y ↔ w = y := by
  constructor
  · intro same
    rcases lt_trichotomy w y with lt|eq|gt
    · obtain ⟨b,h,ne,z⟩ := BandSample.between nz root candidate lt
      exact False.elim (same ⟨b,z,ne,fun e => h.2.not_ge (e.mp h.1).le⟩)
    · exact eq
    · obtain ⟨b,h,ne,z⟩ := BandSample.between nz candidate root gt
      exact False.elim (same ⟨b,z,ne,fun e => h.2.not_ge (e.mpr h.1).le⟩)
  · rintro rfl ⟨b,_,_,ne⟩
    exact ne Iff.rfl

theorem compare_on {γ : ℝ → ℝ} {I : Set ℝ} {b : ℝ}
    (conn : IsPreconnected I) (c : ContinuousOn γ I) (ha : a ∈ I) (hv : v ∈ I)
    (away : ∀ t ∈ I, γ t ≠ b) : γ a < b ↔ γ v < b := by
  constructor
  · intro lt
    by_contra! ge
    obtain ⟨t,ht,e⟩ := conn.intermediate_value ha hv c (show b ∈ Icc (γ a) (γ v) from ⟨lt.le,ge⟩)
    exact away t ht e
  · intro lt
    by_contra! ge
    obtain ⟨t,ht,e⟩ := conn.intermediate_value hv ha c (show b ∈ Icc (γ v) (γ a) from ⟨lt.le,ge⟩)
    exact away t ht e

theorem follows {γ : ℝ → ℝ}
    (side : a = l ∨ a = r) (hv : v ∈ Ioo l r)
    (c : ContinuousOn γ (Icc l r)) (root : p.eval (γ a) = 0)
    (cross : ∀ t ∈ Ioo l r, separator p (γ t) → q.eval t = 0)
    (out : q.eval v ≠ 0) (clear : NearCut.Clear q a v) :
    ∀ b, separator p b → (γ a < b ↔ γ v < b) := by
  intro b hb
  have free (t : ℝ) (ht : t ∈ Ioo l r) (e : γ t = b) : q.eval t = 0 :=
    cross t ht (e.symm ▸ hb)
  have start : γ a ≠ b := fun e => hb.2 (e ▸ root)
  have finish : γ v ≠ b := fun e => out (free v hv e)
  rcases side with left|right
  · subst a
    apply compare_on (I:=Icc l v) isPreconnected_Icc
      (c.mono (Icc_subset_Icc le_rfl hv.2.le)) (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le)
    intro t ht e
    rcases ht.1.eq_or_lt with eq|lt
    · exact start (eq.symm ▸ e)
    rcases ht.2.eq_or_lt with eq|gt
    · exact finish (eq ▸ e)
    exact clear.1 ⟨t,free t ⟨lt,gt.trans hv.2⟩ e,lt,gt⟩

  · subst a
    apply compare_on (I:=Icc v r) isPreconnected_Icc
      (c.mono (Icc_subset_Icc hv.1.le le_rfl)) (right_mem_Icc.mpr hv.2.le) (left_mem_Icc.mpr hv.2.le)
    intro t ht e
    rcases ht.1.eq_or_lt with eq|lt
    · exact finish (eq.symm ▸ e)
    rcases ht.2.eq_or_lt with eq|gt
    · exact start (eq ▸ e)
    exact clear.2 ⟨t,free t ⟨hv.1.trans lt,gt⟩ e,lt,gt⟩

theorem identify {γ : ℝ → ℝ} (side : a = l ∨ a = r) (hv : v ∈ Ioo l r)
    (c : ContinuousOn γ (Icc l r)) (nz : p ≠ 0) (root : p.eval (γ a) = 0)
    (cross : ∀ t ∈ Ioo l r, separator p (γ t) → q.eval t = 0)
    (out : q.eval v ≠ 0) (clear : NearCut.Clear q a v) (candidate : p.eval y = 0) :
    agrees p (γ v) y ↔ γ a = y := by
  have e := follows side hv c root cross out clear
  rw [← unique nz root candidate]
  apply not_congr
  refine exists_congr fun b => ?_
  by_cases h : separator p b
  · rw [e b h]
  · unfold separator at h
    by_cases z : (BandSample.refinePoly p).eval b = 0
    · simp [z,show p.eval b = 0 from not_not.mp (fun ne => h ⟨z,ne⟩)]
    · simp [z]

#print axioms identify
end
end Bridge.Workspace.PortChoice
