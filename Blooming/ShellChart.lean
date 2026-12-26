import ShellBounded

namespace SaddleShell
noncomputable section
open Set

def mix3 (P Q : Point) (u : ℝ) : Point :=
  ((1-u)*P.1+u*Q.1,(1-u)*P.2.1+u*Q.2.1,(1-u)*P.2.2+u*Q.2.2)

structure Placement where
  f : Point → Point
  cont : Continuous f
  rigid : ∀ P Q, sqDist (f P) (f Q) = sqDist P Q
  affine : ∀ P Q u, f (mix3 P Q u) = mix3 (f P) (f Q) u

theorem Placement.injective (E : Placement) : Function.Injective E.f := by
  intro P Q h
  have he := E.rigid P Q
  rw [h] at he
  unfold sqDist at he
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have h1 := sq_nonneg (P.1-Q.1)
  have h2 := sq_nonneg (P.2.1-Q.2.1)
  have h3 := sq_nonneg (P.2.2-Q.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

structure Model (D : Set Point) (μ : ℝ) where
  n : ℕ
  K : Fin (n+1) → Side
  F : Panel K μ
  A : Corners K μ
  k : ℕ
  L : Fin (k+1) → Side
  reference : Frame L
  domain : D = cell L
  outline : Rim L (Fin (n+1))
  incidence : ∀ i j u v p, u ∈ UnitRange → v ∈ UnitRange → p ∈ UnitRange →
    (outline.edge i u p = outline.edge j v p ↔
      (i = j ∧ u = v) ∨ (A.endpoint i j u ∧ A.endpoint j i v))
  t : ℝ
  size : Panel.Sized K μ t
  E : Placement

namespace Model
variable {D : Set Point} {μ p u : ℝ} {P Q : Point} (M : Model D μ)

theorem compatible : M.outline.matching (M.A.rim M.F) := by
  intro i j u v p hu hv hp
  exact (M.incidence i j u v p hu hv hp).trans (M.A.edge_contacts M.F hu hv hp).symm

def localMap := M.outline.chart (M.A.rim M.F) M.reference (M.F.fan M.A 0)

theorem local_cont : ContinuousOn M.localMap D := by
  exact (M.outline.chart_cont _ M.reference (M.F.fan M.A 0) M.compatible).mono M.domain.subset

theorem local_inj : InjOn M.localMap D := by
  exact (M.outline.chart_injective _ M.reference (M.F.fan M.A 0) M.compatible).mono M.domain.subset

theorem local_image : M.localMap '' D = cell M.K := by
  exact (congrArg (fun S => M.localMap '' S) M.domain).trans (M.outline.chart_onto _ _ _ M.compatible)

theorem local_in (hp : P ∈ D) : M.localMap P ∈ cell M.K := by
  rw [← M.local_image]
  exact ⟨P,hp,rfl⟩

theorem local_depth (hp : P ∈ D) : (M.localMap P).2.2 = P.2.2 := by
  rw [M.domain] at hp
  exact M.outline.chart_depth _ _ _ M.compatible hp

theorem local_edge (i : Fin (M.n+1)) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    M.localMap (M.outline.edge i u p) = M.A.edge i u p :=
  M.outline.chart_edge _ _ _ M.compatible i hu hp

theorem edge_inverse (i : Fin (M.n+1)) (hp : P ∈ D)
    (h : (M.K i).slack (M.localMap P).1 (M.localMap P).2.1 (M.localMap P).2.2 = 0) :
    ∃ u ∈ UnitRange, P = M.outline.edge i u P.2.2 := by
  have hh := M.local_in hp
  obtain ⟨v,hv,hx,hy⟩ := (M.F.edge_exact (M.A.l i) (M.A.r i) (M.A.distinct i)
    (show (M.localMap P).2.2 ∈ UnitRange from hh.1)
    (x := (M.localMap P).1) (y := (M.localMap P).2.1)).mp ⟨hh,h⟩
  have hp' : P.2.2 ∈ UnitRange := (M.domain ▸ hp : P ∈ cell M.L).1
  refine ⟨v,hv,M.local_inj hp ?_ ?_⟩
  · exact M.domain.symm.subset (M.outline.on i v P.2.2 hv hp').1
  · rw [M.local_edge i hv hp',← M.local_depth hp]
    exact Prod.ext hx (Prod.ext hy rfl)

theorem positive : 0 < M.t := by
  have h := M.F.small.1
  exact lt_of_lt_of_le (by positivity) M.size.1.1

def physical (P : Point) := M.E.f (placed M.t P)

def chart := M.physical ∘ M.localMap

theorem physical_cont : Continuous M.physical :=
  M.E.cont.comp (show Continuous (placed M.t) by unfold placed; fun_prop)

theorem physical_inj : Function.Injective M.physical :=
  fun _ _ h => Panel.same_place M.positive (M.E.injective h)

theorem chart_cont : ContinuousOn M.chart D :=
  M.physical_cont.comp_continuousOn M.local_cont

theorem chart_inj : InjOn M.chart D :=
  fun _ hp _ hq he => M.local_inj hp hq (M.physical_inj he)

theorem chart_image : M.chart '' D = M.physical '' cell M.K := by
  rw [chart,image_comp,M.local_image]

def front := M.physical '' {P | P ∈ cell M.K ∧ P.2.2 = 0}

theorem near_front (hp : P ∈ D) :
    ∃ Q ∈ M.front, sqDist (M.chart P) Q ≤ (20*radius μ)^2 := by
  have hh := M.local_in hp
  obtain ⟨z,w,hzw,hb⟩ := M.F.cell_tube (x := (M.localMap P).1)
    (y := (M.localMap P).2.1) (p := (M.localMap P).2.2)
    hh M.positive (thickness M.F.small M.size.1.2).le
  refine ⟨_,⟨(z,w,0),⟨hzw,rfl⟩,rfl⟩,?_⟩
  simp only [chart,Function.comp_apply,physical,M.E.rigid,placed,zero_mul]
  linarith [sq_nonneg (radius μ)]

def mark (i : Fin (M.n+1)) (u p : ℝ) := M.physical (M.A.edge i u p)

theorem mark_edge (i : Fin (M.n+1)) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    M.chart (M.outline.edge i u p) = M.mark i u p := by
  simp only [chart,Function.comp_apply,M.local_edge i hu hp,mark]

theorem bilinear (i : Fin (M.n+1)) (u p : ℝ) :
    M.mark i u p = mix3 (mix3 (M.mark i 0 0) (M.mark i 0 1) p)
      (mix3 (M.mark i 1 0) (M.mark i 1 1) p) u := by
  unfold mark physical
  rw [← M.E.affine,← M.E.affine,← M.E.affine]
  apply congrArg M.E.f
  simp only [mix3,placed,Corners.edge,Corner.X,Corner.Y,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

end Model
end
end SaddleShell
