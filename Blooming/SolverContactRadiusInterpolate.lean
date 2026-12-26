import SolverContactRadiusPlane

namespace Bridge.Workspace.Envelope
open Complexity Finset FiniteDrawing.FiniteZero Thom Rational
noncomputable section

def weigh (D : ℕ) (w f : Polar.Table) (b i : ℕ) : ℤ :=
  ∑ u ∈ range (D+1), (∑ l ∈ range (D+1), f u l * Grid.coeff D w b l) * Grid.coeff D w i u

theorem weigh_eval {F : ℝ → ℝ → ℝ} {D : ℕ} {w f : Polar.Table}
    (h : Plane D F) (mom : Grid.Moments D w) (hf : ∀ i j, (f i j : ℝ) = F i j) (v t : ℝ) :
    Param.Bivariate D D (weigh D w f) v t = (Grid.scale D w : ℝ) *
      ((Grid.scale D w : ℝ) * F v t) := by
  let L (b : ℕ) (x : ℝ) :=
    ∑ l ∈ range (D+1), F x l * (Grid.coeff D w b l : ℝ)
  have ld (b : ℕ) : Bounded D (L b) := by
    apply Bounded.sum (v:=fun l x => F x l * (Grid.coeff D w b l : ℝ))
    intro l
    exact ((h.first l).mul (Bounded.const _)).mono (Nat.le_refl _)
  have eval (b : ℕ) : value D (fun i => (weigh D w f b i : ℝ)) v =
      (Grid.scale D w : ℝ) * L b v := by
    simp only [weigh,value,Int.cast_sum,Int.cast_mul,hf]
    exact (ld b).interpolate mom v
  unfold Param.Bivariate Extremum.twoValue
  simp only [eval]
  unfold value
  simp only [mul_assoc]
  rw [← mul_sum]
  exact congrArg ((Grid.scale D w : ℝ) * ·) ((h.second v).interpolate mom t)

variable {X : Type} {s : X → Word} {D : X → ℕ} {w f : X → Polar.Table}

theorem weigh_space (hD : Short s D) (hw : Walk.Entries s w)
    (hf : Walk.Entries s f) : Walk.Entries s (fun x => weigh (D x) (w x) (f x)) := by
  have table : Walk.Entries s (fun x => Grid.coeff (D x) (w x)) :=
    Grid.coeff_space (w:=w) hD hw
  intro Y u x b i ctx hb hi
  let g (y : Y) (v : ℕ) := ∑ l ∈ range (D (x y)+1),
    f (x y) v l * Grid.coeff (D (x y)) (w (x y)) (b y) l
  have read : IntFamily u (fun y v => g y v * Grid.coeff (D (x y)) (w (x y)) (i y) v) := by
    intro Z t y v hy hv
    have sub := ctx.lift y hy
    have inner : IntFamily t (fun z l => f (x (y z)) (v z) l *
        Grid.coeff (D (x (y z))) (w (x (y z))) (b (y z)) l) := by
      intro W r z l hz hl
      have next := sub.lift z hz
      exact (hf (x ∘ y ∘ z) next (hv.lift z hz) hl).mul
        (table (x ∘ y ∘ z) next (hb.lift (y ∘ z) (hy.lift z hz)) hl)
    exact (inner.sum (hD.succ.lift (x ∘ y) sub)).mul (table (x ∘ y) sub (hi.lift y hy) hv)
  exact read.sum (hD.succ.lift x ctx)

theorem interpolate {F : X → ℝ → ℝ → ℝ} (hD : Short s D) (hf : Walk.Entries s f)
    (ok : ∀ x, Plane (D x) (F x)) (ev : ∀ x i j, (f x i j : ℝ) = F x i j) :
    ∃ g : X → Polar.Table, Walk.Entries s g ∧ ∀ x, Param.BivarNZ (D x) (D x) (g x) ∧
      ∀ v t, F x v t = 0 → Param.Bivariate (D x) (D x) (g x) v t = 0 := by
  obtain ⟨w,hw,spec⟩ := Grid.family hD
  refine ⟨fun x => weigh (D x) (w x) (f x),weigh_space (w:=w) (f:=f) hD hw hf,fun x => ⟨(ok x).nonzero ?_,?_⟩⟩
  · intro v t nz
    have ne := (Grid.scale_real_pos (spec x)).ne'
    rw [weigh_eval (ok x) (spec x) (ev x)]
    exact mul_ne_zero ne (mul_ne_zero ne nz)
  · intro v t zero
    rw [weigh_eval (ok x) (spec x) (ev x),zero,mul_zero,mul_zero]

#print axioms interpolate
end
end Bridge.Workspace.Envelope
