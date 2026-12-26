import PolygonOffsetsBase

noncomputable section
namespace SaddlePolygon.Ortho.Offsets
open Boundary FreeNet Set Real SaddleShell.EndShift
open SaddleShell (Panel)

variable {E V : Type} [Fintype E] [Fintype V]
variable (G : Network E V) (j₀ : V) (i : Pin E V) (P : Outline (onLeaf G j₀ i))
variable (μ : ℝ) (φ : Pin E V → ℝ)

abbrev BladeIndex := (bladePoly G j₀ i P).Index (leafStart G j₀ i P)

def endpoint (j : Slots E V) (k : BladeIndex G j₀ i P) :=
  adjust (leafSides G j₀ i P 0 0) (leafSides G j₀ i P 0 k) (D μ (φ i))
    (run (K μ φ (baseIndex (some i))) (K μ φ j) (D μ (φ i)) (μ^10))

def leafValue (k : BladeIndex G j₀ i P) :=
  if k = 0 then -D μ (φ i)
  else if k = 0+1 then endpoint G j₀ i P μ φ (baseIndex (some i) - 1) (0+1)
  else if k = 0-1 then endpoint G j₀ i P μ φ (baseIndex (some i) + 1) (0-1)
  else μ^10

def bladeShift := onVertices (bladePoly G j₀ i P) (leafStart G j₀ i P) (leafValue G j₀ i P μ φ)
abbrev U := leafSides G j₀ i P (bladeShift G j₀ i P μ φ)

theorem blade_eval (k : BladeIndex G j₀ i P) :
    (U G j₀ i P μ φ k).shift = leafValue G j₀ i P μ φ k :=
  eval _ _ _ k

theorem leaf : (U G j₀ i P μ φ 0).shift = -D μ (φ i) := by
  rw [blade_eval,leafValue,ite_eq_left rfl]

variable {G j₀ i P μ} (m : (bladePoly G j₀ i P).Margin μ)
include m

theorem l : (U G j₀ i P μ φ (0+1)).shift =
    adjust (U G j₀ i P μ φ 0) (U G j₀ i P μ φ (0+1)) (D μ (φ i))
      (run (K μ φ (baseIndex (some i))) (K μ φ (baseIndex (some i) - 1)) (D μ (φ i))
        (K μ φ (baseIndex (some i) - 1)).shift) := by
  let C := leafCorners G j₀ i P m 0
  have nz : (0+1 : BladeIndex G j₀ i P) ≠ 0 := (C.l 0).different.symm
  rw [blade_eval,leafValue,ite_eq_right nz,ite_eq_left rfl,prevS]
  rfl

theorem r : (U G j₀ i P μ φ (0-1)).shift =
    adjust (U G j₀ i P μ φ 0) (U G j₀ i P μ φ (0-1)) (D μ (φ i))
      (run (K μ φ (baseIndex (some i))) (K μ φ (baseIndex (some i) + 1)) (D μ (φ i))
        (K μ φ (baseIndex (some i) + 1)).shift) := by
  let C := leafCorners G j₀ i P m 0
  have nz : (0-1 : BladeIndex G j₀ i P) ≠ 0 := (C.r 0).different.symm
  have ne : (0-1 : BladeIndex G j₀ i P) ≠ 0+1 := (C.distinct 0).symm
  rw [blade_eval,leafValue,ite_eq_right nz,ite_eq_right ne,ite_eq_left rfl,nextS]
  rfl

variable {φ} (b : (basePoly E V).Margin μ) (ha : φ i ∈ Icc (4*π/9) (5*π/9))
include b ha

theorem nonhinge (k : BladeIndex G j₀ i P) (hk : 0 ≠ k) :
    Good μ (leafValue G j₀ i P μ φ k) := by
  let C := leafCorners G j₀ i P m 0
  let B := (basePoly E V).namedCorners (baseStart none) b (baseShift μ φ)
  rw [leafValue,ite_eq_right hk.symm]
  split
  · exact adjustment m.small ha (B.l (baseIndex (some i))).angle (C.l 0).angle
  split
  · exact adjustment m.small ha (B.r (baseIndex (some i))).angle (C.r 0).angle
  · exact nominal m.small

theorem positive (k : BladeIndex G j₀ i P) (hk : 0 ≠ k) :
    0 < (U G j₀ i P μ φ k).shift := by
  rw [blade_eval]
  exact (nonhinge m b ha k hk).pos m.small

theorem leafBound : ∀ v, |bladeShift G j₀ i P μ φ v| ≤ 3*μ^10/μ := by
  apply transfer
  intro k
  by_cases hk : 0 = k
  · subst k
    rw [leafValue,ite_eq_left rfl]
    exact depth_bound m.small ha
  · exact (nonhinge m b ha k hk).bound m.small

theorem leafPanel : Panel (U G j₀ i P μ φ) μ :=
  (bladePoly G j₀ i P).namedPanel (leafStart G j₀ i P) m _ (leafBound m b ha)

theorem leafSized : Panel.Sized (U G j₀ i P μ φ) μ (T μ) := by
  refine ⟨thickness μ,?_⟩
  intro k
  by_cases hk : 0 = k
  · subst k
    rw [leaf]
    exact fun p => False.elim ((not_lt_of_ge (neg_nonpos.mpr (depth m.small ha).1.le)) p)
  · rw [blade_eval]
    exact fun _ => (nonhinge m b ha k hk).1

#print axioms leafPanel
#print axioms leafSized
#print axioms positive
#print axioms l
#print axioms r
end SaddlePolygon.Ortho.Offsets
