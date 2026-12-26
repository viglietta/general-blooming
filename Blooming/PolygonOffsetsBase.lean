import PolygonOrthoScale
import EndConnection

noncomputable section
namespace SaddlePolygon.Ortho.Offsets
open Boundary FreeNet Set Real SaddleShell.EndShift
open SaddleShell (Panel inset Side)

def T (μ : ℝ) := (μ^10)^2
def D (μ φ : ℝ) := inset φ (T μ) (T μ)
def Good (μ x : ℝ) : Prop := μ^10*μ/3 < x ∧ x < 3*μ^10/μ

section Estimates
variable {μ α x : ℝ}

theorem thickness (μ : ℝ) : T μ ∈ Icc ((μ^10)^2) ((1+μ^4)*(μ^10)^2) := by
  exact ⟨le_rfl,le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))⟩

theorem depth (h : μ ∈ Ioo (0:ℝ) (1/100)) (ha : α ∈ Icc (4*π/9) (5*π/9)) :
    0 < D μ α ∧ D μ α < 13/10*(μ^10)^2 := by
  have hp := h.1
  have ht : 0 < T μ := by unfold T; positivity
  have e : T μ ∈ Icc (T μ) (101/100*T μ) := ⟨le_rfl,by linarith⟩
  obtain ⟨l,r⟩ := SaddleShell.inset_bounds ht e e ha
  exact ⟨lt_trans (by positivity) l,r⟩

theorem nominal (h : μ ∈ Ioo (0:ℝ) (1/100)) : Good μ (μ^10) := by
  have u := pow_pos h.1 10
  have k := mul_lt_mul_of_pos_left h.2 u
  exact ⟨by linarith,(lt_div_iff₀ h.1).mpr (by linarith)⟩

theorem Good.pos (hx : Good μ x) (h : μ ∈ Ioo (0:ℝ) (1/100)) : 0 < x := by
  have hp := h.1
  exact lt_trans (by positivity) hx.1

theorem Good.bound (hx : Good μ x) (h : μ ∈ Ioo (0:ℝ) (1/100)) : |x| ≤ 3*μ^10/μ := by
  rw [abs_of_pos (hx.pos h)]
  exact hx.2.le

theorem depth_bound (h : μ ∈ Ioo (0:ℝ) (1/100)) (ha : α ∈ Icc (4*π/9) (5*π/9)) :
    |-D μ α| ≤ 3*μ^10/μ := by
  obtain ⟨p,k⟩ := depth h ha
  rw [abs_neg,abs_of_pos p]
  exact le_trans (show D μ α ≤ μ^10 by
    linarith [inset_tiny h k,mul_lt_mul_of_pos_left h.2 (pow_pos h.1 10)]) (nominal h).2.le

theorem adjustment (h : μ ∈ Ioo (0:ℝ) (1/100)) (ha : α ∈ Icc (4*π/9) (5*π/9))
    {R S U W : Side} (first : μ ≤ |R.det S|) (second : μ ≤ |U.det W|) :
    Good μ (adjust U W (D μ α) (run R S (D μ α) (μ^10))) := by
  obtain ⟨p,k⟩ := depth h ha
  have u := pow_pos h.1 10
  exact allowed h p.le k second (travel h (by linarith) (by linarith) p.le k first)
end Estimates

section Relabel
variable {Q : Set Point} (P : Outline Q) (i : P.Vertex) (x : P.Index i → ℝ)

def onVertices (v : P.Vertex) := x ((P.labels i).symm v)

theorem eval (j : P.Index i) :
    (P.namedSide i (onVertices P i x) j).shift = x j :=
  congrArg x ((P.labels i).symm_apply_apply j)

theorem transfer {μ : ℝ} (h : ∀ j, |x j| ≤ 3*μ^10/μ) :
    ∀ v, |onVertices P i x v| ≤ 3*μ^10/μ :=
  fun v => h ((P.labels i).symm v)
end Relabel

variable {E V : Type} [Fintype E] [Fintype V]
variable (μ : ℝ) (φ : Pin E V → ℝ)

open Classical in
def rootValue (j : Slots E V) :=
  if h : ∃ i : Pin E V, baseIndex (some i) = j then -D μ (φ h.choose) else μ^10

def baseShift := onVertices (basePoly E V) (baseStart none) (rootValue μ φ)
abbrev K := (basePoly E V).namedSide (baseStart none) (baseShift μ φ)

theorem root (i : Pin E V) : (K μ φ (baseIndex (some i))).shift = -D μ (φ i) := by
  have h : ∃ k : Pin E V, baseIndex (some k) = baseIndex (some i) := ⟨i,rfl⟩
  have he : h.choose = i := Option.some.inj (baseIndex_inj h.choose_spec)
  rw [K,baseShift,eval,rootValue,dite_eq_left h,he]

theorem plain (j : Slots E V) (hj : ∀ i : Pin E V, baseIndex (some i) ≠ j) :
    (K μ φ j).shift = μ^10 := by
  rw [K,baseShift,eval,rootValue,dite_eq_right (not_exists.mpr hj)]

theorem prevS (i : Pin E V) : (K μ φ (baseIndex (some i) - 1)).shift = μ^10 := by
  apply plain
  intro k h
  exact separate (some k) (some i) (eq_sub_iff_add_eq.mp h)

theorem nextS (i : Pin E V) : (K μ φ (baseIndex (some i) + 1)).shift = μ^10 :=
  plain μ φ _ fun k => (separate (some i) (some k)).symm

theorem bridge : (K μ φ 0).shift = μ^10 := by
  apply plain
  intro k h
  have he := baseIndex_inj (h.trans (spare_zero E V).symm)
  contradiction

theorem offset : (K μ φ 0).shift ∈ Icc (μ^10) ((1+μ^4)*μ^10) := by
  rw [bridge]
  exact ⟨le_rfl,le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))⟩

theorem others (j : Slots E V) (hj : ∀ i : Pin E V, baseIndex (some i) ≠ j) :
    (K μ φ j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10) := by
  rw [plain μ φ j hj]
  exact ⟨mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)),le_rfl⟩

variable {μ φ} (r : (basePoly E V).Margin μ) (angles : ∀ i, φ i ∈ Icc (4*π/9) (5*π/9))
include r angles

theorem baseBound : ∀ v, |baseShift μ φ v| ≤ 3*μ^10/μ := by
  apply transfer
  intro j
  unfold rootValue
  split
  · exact depth_bound r.small (angles _)
  · exact (nominal r.small).bound r.small

theorem basePanel : Panel (K μ φ) μ :=
  (basePoly E V).namedPanel (baseStart none) r _ (baseBound r angles)

theorem baseSized : Panel.Sized (K μ φ) μ (T μ) := by
  refine ⟨thickness μ,?_⟩
  intro j
  by_cases h : ∃ i : Pin E V, baseIndex (some i) = j
  · obtain ⟨i,rfl⟩ := h
    rw [root]
    exact fun p => False.elim ((not_lt_of_ge (neg_nonpos.mpr (depth r.small (angles i)).1.le)) p)
  · rw [plain μ φ j (not_exists.mp h)]
    exact fun _ => (nominal r.small).1

#print axioms basePanel
#print axioms baseSized
#print axioms root
end SaddlePolygon.Ortho.Offsets
