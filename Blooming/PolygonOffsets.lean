import PolygonOffsetsLeaf

noncomputable section
namespace SaddlePolygon.Ortho.Offsets
open Boundary FreeNet Set Real SaddleShell.EndShift
open SaddleShell (Panel inset)

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {A : Outlines G j₀} {μ : ℝ}

abbrev BladeShifts (G : Network E V) (j₀ : V) (A : Outlines G j₀) :=
  ∀ i, (bladePoly G j₀ i (A i)).Vertex → ℝ

section Charts
variable (b : (basePoly E V).Vertex → ℝ) (w : BladeShifts G j₀ A)
variable (s : Scale G j₀ A μ)

abbrev baseK := (basePoly E V).namedSide (baseStart none) b
abbrev bladeK (i : Pin E V) := leafSides G j₀ i (A i) (w i)
abbrev baseC := (basePoly E V).namedCorners (baseStart none) s.root b
abbrev bladeC (i : Pin E V) := leafCorners G j₀ i (A i) (s.blade i) (w i)

structure Compatible (φ : Pin E V → ℝ) : Prop where
  base : Panel (baseK b) μ
  blades : ∀ i, Panel (bladeK w i) μ
  sized : Panel.Sized (baseK b) μ (T μ)
  sizes : ∀ i, Panel.Sized (bladeK w i) μ (T μ)
  offset : (baseK b 0).shift ∈ Icc (μ^10) ((1+μ^4)*μ^10)
  others : ∀ j, (∀ i : Pin E V, baseIndex (some i) ≠ j) →
    (baseK b j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10)
  positive : ∀ i j, 0 ≠ j → 0 < (bladeK w i j).shift
  root : ∀ i, (baseK b (baseIndex (some i))).shift = -inset (φ i) (T μ) (T μ)
  leaf : ∀ i, (bladeK w i 0).shift = -inset (φ i) (T μ) (T μ)
  l : ∀ i, (bladeK w i ((bladeC w s i).left 0)).shift =
    adjust (bladeK w i 0) (bladeK w i ((bladeC w s i).left 0)) (inset (φ i) (T μ) (T μ))
      (run (baseK b (baseIndex (some i))) (baseK b ((baseC b s).left (baseIndex (some i))))
        (inset (φ i) (T μ) (T μ)) (baseK b ((baseC b s).left (baseIndex (some i)))).shift)
  r : ∀ i, (bladeK w i ((bladeC w s i).right 0)).shift =
    adjust (bladeK w i 0) (bladeK w i ((bladeC w s i).right 0)) (inset (φ i) (T μ) (T μ))
      (run (baseK b (baseIndex (some i))) (baseK b ((baseC b s).right (baseIndex (some i))))
        (inset (φ i) (T μ) (T μ)) (baseK b ((baseC b s).right (baseIndex (some i)))).shift)
end Charts

variable (s : Scale G j₀ A μ) {φ : Pin E V → ℝ} (angles : ∀ i, φ i ∈ Icc (4*π/9) (5*π/9))
include angles

theorem compatible :
    Compatible (baseShift μ φ) (fun i => bladeShift G j₀ i (A i) μ φ) s φ where
  base := basePanel s.root angles
  blades i := leafPanel (s.blade i) s.root (angles i)
  sized := baseSized s.root angles
  sizes i := leafSized (s.blade i) s.root (angles i)
  offset := offset μ φ
  others := others μ φ
  positive i := positive (s.blade i) s.root (angles i)
  root := root μ φ
  leaf i := leaf G j₀ i (A i) μ φ
  l i := l φ (s.blade i)
  r i := r φ (s.blade i)

theorem exists_shifts :
    ∃ (b : (basePoly E V).Vertex → ℝ) (w : BladeShifts G j₀ A), Compatible b w s φ :=
  ⟨_,_,compatible s angles⟩

#print axioms compatible
#print axioms exists_shifts
end SaddlePolygon.Ortho.Offsets
