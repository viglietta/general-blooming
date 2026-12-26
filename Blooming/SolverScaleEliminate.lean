import SolverScaleOdd

namespace Bridge.Workspace.Scale
open Complexity FiniteDrawing.FiniteZero.Thom Param Finset
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n M N R U D : X → ℕ}
  {G : ∀ x, Fin (n x) → Polar.Table} {p : X → ℕ → Poly} {e : X → ℕ → ℕ → ℕ}

def order (n D : ℕ) := Polar.order (n+1) (D+1)
def degree (n D M U : ℕ) := Param.extent 1 (n+1) D
  (ScaleFamily.bound n D M + ScaledTest.bound D U (n*M))

theorem eliminate (hn : Space s (fun x => ones (n x)))
    (hM : Short s M) (hN : Short s N) (hR : Short s R) (hU : Short s U) (hD : Short s D)
    (hg : AxisAccess s G) (nz : ∀ x i, BivarNZ (M x) (N x) (G x i))
    (hp : PolyFamily s p) (he : Rewrite.FastPowers s (fun x _ => e x))
    (le : ∀ x, N x ≤ D x + 1) (even : ∀ x, ∃ m, D x = 2*m)
    (de : ∀ x l, l < R x → Rewrite.weight (n x) (e x l) ≤ D x)
    (dp : ∀ x l, l < R x → natDegree (p x l) ≤ U x) :
    let A := fun x => ScaleFamily.A (M x) (N x) 1 (G x)
    let H := fun x => degree (n x) (D x) (M x) (U x)
    let K := fun x => order (n x) (D x)
    Short s H ∧ Short s K ∧ PolyAccess s A ∧ ∃ c, Walk.Entries s c ∧ ∀ x,
      A x ≠ 0 ∧ natDegree (A x) ≤ n x * M x ∧ BivarNZ (H x) (K x) (c x) ∧
      ∀ t v C : ℝ, ∀ z : Fin (n x) → ℝ,
        (∀ i, Bivariate (M x) (N x) (G x i) t (z i) = 0) →
        C*v = (∑ l ∈ range (R x), (p x l).eval t * Polar.mon (n x)
          (LeanCanny.ETR.Formula.extend z) (e x l)) →
        ∃ y, Bivariate (H x) (K x) (c x) t y = 0 ∧
          y^(D x+1) = C*(A x).eval t^(D x+1)*v := by
  intro A H K
  have dim := Short.ofUnary hn
  obtain ⟨hB,hA,_,hr,law⟩ := ScaleFamily.family (G:=G) dim hD hM hN (ExactInt.const s 1)
    hg le (fun _ => by decide) nz
  obtain ⟨hE,hq,eval⟩ := ScaledTest.equation (e:=e) (A:=A) (p:=p)
    dim hD hU (dim.mul hM) hp he hA de dp (fun x => (law x).2.1)
  obtain ⟨L,a,b,w,hL,ha,hb,hw,deg,sol⟩ := ScaleMerge.merge
    (g:=fun x => ScaleFamily.rows (D x) (M x) (N x) 1 (G x))
    (q:=fun x => ScaledTest.row (n x) (D x) (p x) (e x) (A x)) (e:=e) hn hD hB hE hR hr hq he de
  have hK : Short s K := (Short.const s 2).mul (hD.succ.radixPow hn.unarySucc)
  have hH : Short s H := (Short.const s (2*1)).mul (hK.mul (hB.add hE))
  obtain ⟨q,hw',ok⟩ := Param.construct (Space.unaryConst s 1) hn.unarySucc hD
    (hB.add hE) hL dim (fun _ => Nat.lt_succ_self _) (ExactInt.const s 1)
    (fun _ => by decide) ha hb hw deg
  refine ⟨hH,hK,hA,fun x j i => q x i j,?_,fun x =>
    ⟨(law x).1,(law x).2.1,?_,?_⟩⟩
  · intro Y u x i j ctx hi hj
    exact hw' x ctx hj hi
  · obtain ⟨u,lt,j,lj,ne⟩ := (ok x).1
    rw [pow_one] at lt
    exact ⟨j,lj,u,Nat.le_of_lt_succ lt,ne⟩
  · intro t v C z roots value
    obtain ⟨m,hm⟩ := even x
    obtain ⟨y,hy⟩ : ∃ y : ℝ, y^(D x+1) = C*(A x).eval t^(D x+1)*v := by
      rw [hm]
      exact odd_surj _ _
    let u := LeanCanny.ETR.Formula.extend z
    let Y (j : ℕ) := if j = n x then y else (A x).eval t * u j
    have yl (j : ℕ) (hj : j < n x) : Y j = (A x).eval t * u j := ite_eq_right hj.ne
    have yt : Y (n x) = y := by simp [Y]
    refine ⟨y,?_,hy⟩
    rw [← univariate]
    apply (ok x).2 (fun _ => t) Y
    · apply sol x _ _ t rfl
      · intro i
        rw [yl i.val i.isLt]
        simpa only [u,LeanCanny.ETR.Formula.extend,dite_eq_left i.isLt] using
          (law x).2.2 i |>.2.2 t (z i) (roots i)
      · rw [yt,hy]
        exact eval x t v C u Y yl value
    · simp [yt]

#print axioms eliminate
end
end Bridge.Workspace.Scale
