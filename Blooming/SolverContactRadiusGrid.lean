import SolverContactRadiusPlane
import SolverLevelSearch
import SolverWalkProduct

namespace Bridge.Workspace.Envelope
open Complexity Finset FiniteDrawing.FiniteZero Thom Rational
noncomputable section

def grid (M N : ℕ) (g : Polar.Table) (v t : ℕ) : ℤ :=
  ∑ b ∈ range (N+1), (∑ i ∈ range (M+1), g b i * (v : ℤ)^i) * (t : ℤ)^b

theorem grid_eval (M N : ℕ) (g : Polar.Table) (v t : ℕ) :
    (grid M N g v t : ℝ) = Param.Bivariate M N g v t := by
  simp only [grid,Param.Bivariate,Extremum.twoValue,value,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast]

variable {X : Type} {s : X → Word} {M N d n : X → ℕ} {p : X → Poly}
    {g : X → Polar.Table} {G : X → ℕ → Polar.Table}

theorem grid_space (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g) :
    Walk.Entries s (fun x => grid (M x) (N x) (g x)) := by
  intro Y u x v t ctx hv ht
  let F (y : Y) (b : ℕ) := atNat (g (x y) b) (M (x y)) (v y) * (t y : ℤ)^b
  have read : IntFamily u F := by
    intro Z r y b hy hb
    have sub := ctx.lift y hy
    have row : IntFamily r (fun z => g (x (y z)) (b z)) := by
      intro W h z i hz hi
      exact hg (x ∘ y ∘ z) (sub.lift z hz) (hb.lift z hz) hi
    exact (atNat_space row (hM.lift (x ∘ y) sub) (hv.lift y hy)).mul
      ((ht.lift y hy).exactInt.pow hb)
  exact read.sum (hN.succ.lift x ctx)

theorem many_space (hM : Short s M) (hN : Short s N) (hG : Walk.Sequence s G)
    (hn : Short s n) :
    Walk.Entries s (fun x v t => ∏ j ∈ range (n x), grid (M x) (N x) (G x j) v t) := by
  intro Y u x v t ctx hv ht
  have read : IntFamily u (fun y j => grid (M (x y)) (N (x y)) (G (x y) j) (v y) (t y)) := by
    intro Z r y j hy hj
    have sub := ctx.lift y hy
    have table : Walk.Entries r (fun z => G (x (y z)) (j z)) := by
      intro W h z a b hz ha hb
      exact hG (x ∘ y ∘ z) (sub.lift z hz) (hj.lift z hz) ha hb
    exact grid_space (g:=fun z => G (x (y z)) (j z)) (hM.lift (x ∘ y) sub) (hN.lift (x ∘ y) sub) table
      id (Space.id r) (hv.lift y hy) (ht.lift y hy)
  exact read.prod (hn.lift x ctx)

theorem endpoint (h : RootList s p d) :
    ∃ f : X → Polar.Table, Walk.Entries s f ∧ ∀ x,
      Plane (d x) (fun _ t => (p x).eval t) ∧ ∀ v t, (f x v t : ℝ) = (p x).eval (t : ℝ) := by
  obtain ⟨c,hc,eq⟩ := h.coeff
  refine ⟨fun x _ t => atNat (c x) (d x) t,?_,fun x =>
    ⟨⟨?_,?_,?_⟩,fun _ t => atNat_real (h.bound x) (eq x) t⟩⟩
  · intro Y u x v t ctx hv ht
    exact atNat_space (hc.lift x ctx) (h.degree.lift x ctx) ht
  · exact fun t => (Bounded.const _).mono (Nat.zero_le _)
  · exact fun _ => ⟨p x,h.bound x,fun _ => rfl⟩
  · refine Filter.Eventually.of_forall fun _ => ?_
    exact (val_tail (coeff_ne (h.nz x) (h.bound x))).mono fun t ht =>
      (eval_value (h.bound x) t).symm ▸ ht

#print axioms many_space
#print axioms endpoint
end
end Bridge.Workspace.Envelope
