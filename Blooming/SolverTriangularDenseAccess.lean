import SolverTriangularDense
import SolverGridSpace
import SolverRationalSign

namespace Bridge.Workspace.Triangular.Dense
open Complexity Finset Rewrite FiniteDrawing.FiniteZero Thom Rational
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k d b : X → ℕ}
    {c z : X → ℕ → ℤ} {y : X → ℤ} {N : X → ℕ → Poly} {D : X → Poly}

theorem cost_space (hk : Space s (fun x => ones (k x))) (hd : Short s d) (hb : Short s b) :
    Short s (fun x => cost (k x) (d x) (b x)) :=
  (Short.ofUnary hk).mul ((hd.mul hb).add (((Short.const s 2).mul hd).mul hb))

theorem clear_space (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hc : IntFamily s c) (hz : IntFamily s z) (hy : ExactInt s y) :
    ExactInt s (fun x => clear (k x) (d x) (c x) (z x) (y x)) := by
  let P (x : X) (u j : ℕ) :=
    z x j ^ digits (d x) u j * y x ^ (2*d x - digits (d x) u j)
  have rows : IntFamily s (fun x u => c x u * ∏ j ∈ range (k x), P x u j) := by
    intro Y t x u hx hu
    have cols : IntFamily t (fun v => P (x v) (u v)) := by
      intro Z w v j hv hj
      have ctx := hx.lift v hv
      have bound := hd.lift (x ∘ v) ctx
      have exp := digits_space bound (hu.lift v hv) hj
      exact ((hz (x ∘ v) ctx hj).pow exp).mul
        ((hy.lift (x ∘ v) ctx).pow (((Short.const w 2).mul bound).sub exp))
    exact (hc x hx hu).mul (cols.prod ((Short.ofUnary hk).lift x hx))
  apply (rows.sum (hd.succ.radixPow hk)).change
  intro x
  simp only [clear,Int.cast_id,P]

theorem compose (hk : Space s (fun x => ones (k x))) (hd : Short s d)
    (hc : IntFamily s c) (hn : PolyFamily s N) (hy : PolyAccess s D) (hb : Short s b)
    (bn : ∀ x i, natDegree (N x i) ≤ b x) (bd : ∀ x, natDegree (D x) ≤ b x) :
    ∃ Q : X → Poly, PolyAccess s Q ∧ (∀ x, natDegree (Q x) ≤ cost (k x) (d x) (b x)) ∧
      ∀ x a, (D x).eval a ≠ 0 → signed ((Q x).eval a) =
        signed (eval (k x) (d x) (c x) (fun i => (N x i).eval a / (D x).eval a)) := by
  obtain ⟨z,hz,ez⟩ := hn.entries
  obtain ⟨e,he,ee⟩ := hy
  let F (x : X) (a : ℝ) :=
    clear (k x) (d x) (c x) (fun i => (N x i).eval a) ((D x).eval a)
  have hf (x : X) : Bounded (cost (k x) (d x) (b x)) (F x) :=
    bounded (k x) (d x) (c x) (z:=fun i a => (N x i).eval a) (y:=fun a => (D x).eval a)
      (fun i => ⟨N x i,bn x i,fun _ => rfl⟩) ⟨D x,bd x,fun _ => rfl⟩
  let V (x : X) (u : ℕ) :=
    clear (k x) (d x) (c x) (fun i => atNat (z x i) (b x) u) (atNat (e x) (b x) u)
  have hv : IntFamily s V := by
    intro Y t x u hx hu
    have coords : IntFamily t (fun y i => atNat (z (x y) i) (b (x y)) (u y)) := by
      intro Z a y i hy hi
      have pair := hx.lift y hy
      have row : IntFamily a (fun r => z (x (y r)) (i r)) := by
        intro U v r j hr hj
        exact hz ((x ∘ y) ∘ r) (pair.lift r hr) (hi.lift r hr) hj
      exact atNat_space (c:=fun r => z (x (y r)) (i r)) row (hb.lift (x ∘ y) pair) (hu.lift y hy)
    have den := atNat_space (c:=fun y => e (x y)) (he.lift x hx) (hb.lift x hx) hu
    exact clear_space (c:=fun y => c (x y)) (z:=fun y i => atNat (z (x y) i) (b (x y)) (u y))
      (hk.lift x hx) (hd.lift x hx) (hc.lift x hx) coords den
  have ev (x : X) (u : ℕ) : (V x u : ℝ) = F x u := by
    unfold V F
    rw [cast,atNat_real (bd x) (ee x)]
    simp only [fun i => atNat_real (bn x i) (ez x i)]
  obtain ⟨Q,hq,dq,eq⟩ := interpolate_access (v:=V) (cost_space hk hd hb) hf hv ev
  exact ⟨Q,hq,dq,fun x a ha => (eq x a).trans (sign _ _ _ _ ha)⟩

#print axioms compose
end
end Bridge.Workspace.Triangular.Dense
