import SolverScaledTest

namespace Bridge.Workspace.ScaledTest
open FiniteDrawing.FiniteZero.Thom Finset Rewrite Complexity

variable {X : Type} {s : X → Word} {n D L M E l : X → ℕ}
  {p : X → ℕ → Poly} {e : X → ℕ → ℕ → ℕ} {A : X → Poly}

theorem bound_space (hd : Short s D) (hm : Short s M) (hh : Short s E) :
    Short s (fun x => bound (D x) (M x) (E x)) :=
  hm.add (hd.succ.mul hh)

theorem remainder_space (hn : Short s n) (hd : Short s D)
    (he : FastPowers s (fun x _ => e x)) (hl : Short s l) :
    Short s (fun x => D x + 1 - weight (n x) (e x (l x))) := by
  apply hn.boundedFold hd.succ (v:=fun x i => D x + 1 - weight i (e x (l x)))
    (fun x i a => a - e x (l x) i)
  · exact hd.succ.change fun _ => by simp [weight]
  · intro Y u x i a ctx hi ha
    exact ha.sub (he x ctx (Short.const u 0) (hl.lift x ctx) hi)
  · intro x i
    rw [weight,weight,sum_range_succ,Nat.sub_sub]
  · exact fun _ _ _ => Nat.sub_le _ _

theorem scaled_space (hn : Short s n) (hd : Short s D)
    (hp : PolyFamily s p) (he : FastPowers s (fun x _ => e x)) (ha : PolyAccess s A) :
    PolyFamily s (fun x => scaled (n x) (D x) (p x) (e x) (A x)) := by
  intro Y u x l ctx hl
  have exp := remainder_space (e:=fun y => e (x y)) (hn.lift x ctx) (hd.lift x ctx)
    (he.lift x ctx) hl
  exact (hp x ctx hl).mul ((ha.lift x ctx).pow exp)

theorem row_space (hn : Short s n) (hd : Short s D)
    (hp : PolyFamily s p) (he : FastPowers s (fun x _ => e x)) (ha : PolyAccess s A) :
    Walk.Entries s (fun x => row (n x) (D x) (p x) (e x) (A x)) := by
  intro Y u x l j ctx hl hj
  exact (scaled_space (e:=e) hn hd hp he ha x ctx hl).intCoeff hj

theorem equation (hn : Short s n) (hd : Short s D) (hm : Short s M) (hh : Short s E)
    (hp : PolyFamily s p) (he : FastPowers s (fun x _ => e x)) (ha : PolyAccess s A)
    (de : ∀ z l, l < L z → weight (n z) (e z l) ≤ D z)
    (dp : ∀ z l, l < L z → natDegree (p z l) ≤ M z)
    (da : ∀ z, natDegree (A z) ≤ E z) :
    Short s (fun z => bound (D z) (M z) (E z)) ∧
    Walk.Entries s (fun z => row (n z) (D z) (p z) (e z) (A z)) ∧
    ∀ (z : X) (t v C : ℝ) (x y : ℕ → ℝ), (∀ i < n z, y i = (A z).eval t * x i) →
      C * v = (∑ l ∈ range (L z), (p z l).eval t * Polar.mon (n z) x (e z l)) →
      C * (A z).eval t ^ (D z + 1) * v =
        ∑ l ∈ range (L z), ∑ j ∈ range (bound (D z) (M z) (E z) + 1),
          (row (n z) (D z) (p z) (e z) (A z) l j : ℝ) * t ^ j *
            Polar.mon (n z) y (e z l) := by
  refine ⟨bound_space hd hm hh,row_space (e:=e) hn hd hp he ha,?_⟩
  intro z t v C x y hy input
  exact expanded (de z) (dp z) (da z)
    (fun l _ => (scaled_space (e:=e) hn hd hp he ha id (Space.id s) (Short.const s l)).integral z) hy input

#print axioms equation
end Bridge.Workspace.ScaledTest
