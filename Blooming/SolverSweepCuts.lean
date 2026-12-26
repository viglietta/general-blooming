import SolverSweepPick
import SolverPolyInputs

namespace FiniteDrawing.FiniteZero.Sweep.Pick
open Complexity Bridge.Workspace Bridge.Workspace.Extremum
open Thom Set
noncomputable section

def cuts (n m L M N d : ℕ) (p : Matrix) (c : Cube) : Poly :=
  let r := (m+1)^(n+1)
  let s := (M+1)^(n+n+1)
  fromCoeffs L (p (row r L p)) * fromCoeffs d (c (u s N d c) (exp s N d c))

theorem cuts_degree (n m L M N d : ℕ) (p : Matrix) (c : Cube) :
    natDegree (cuts n m L M N d p c) ≤ L+d :=
  (degree_mul_le _ _).trans (Nat.add_le_add (fromCoeffs_degree _ _) (fromCoeffs_degree _ _))

variable {n m L M N d D : ℕ} {p : Matrix} {c : Cube}

theorem cuts_ne (a : ∃ i < (m+1)^(n+1), ∃ j ≤ L, p i j ≠ 0)
    (b : ∃ i < (M+1)^(n+n+1), ∃ j ≤ N, ∃ k ≤ d, c i j k ≠ 0) :
    cuts n m L M N d p c ≠ 0 :=
  product_ne (fromCoeffs_ne (row_ok a).2) (fromCoeffs_ne (pair_ok b).2.2.1)

theorem cuts_card (a : ∃ i < (m+1)^(n+1), ∃ j ≤ L, p i j ≠ 0)
    (b : ∃ i < (M+1)^(n+n+1), ∃ j ≤ N, ∃ k ≤ d, c i j k ≠ 0) :
    let q := cuts n m L M N d p c
    {v | q.eval v = 0}.Finite ∧ {v | q.eval v = 0}.ncard ≤ L+d := by
  let q := cuts n m L M N d p c
  have ne : q ≠ 0 := cuts_ne a b
  have bd : natDegree q ≤ L+d := cuts_degree _ _ _ _ _ _ _ _
  have z := root_count (d:=L+d) (f:=q.coeff) ⟨_,bd,lc_ne ne⟩
  simpa only [← eval_value bd] using z

theorem cuts_regular {P : (Fin n → ℝ) → ℝ} {t : (Fin n → ℝ) → ℝ} {I : Set ℝ}
    (hp : Degree D P) (comp : IsCompact {x | P x = 0}) (cont : ContinuousOn t {x | P x = 0})
    (extrema : Both {x | P x = 0} t m L (fun i j => (p i j : ℝ)))
    (law : ∀ a, Uniform (pairSet {x | P x = 0} t a) (pairedCost n)
        M N (atParameter d (fun i j k => (c i j k : ℝ)) a) (· ≤ ·))
    (a : ∃ i < (m+1)^(n+1), ∃ j ≤ L, p i j ≠ 0)
    (b : ∃ i < (M+1)^(n+n+1), ∃ j ≤ N, ∃ k ≤ d, c i j k ≠ 0)
    (op : IsOpen I) (clear : ∀ v ∈ I, (cuts n m L M N d p c).eval v ≠ 0) :
    Regular {x | P x = 0} t I := by
  obtain ⟨hu,hj,_,lo⟩ := pair_ok b
  refine regular_rows hp comp cont extrema law (row_ok a).1 hu hj ?_ op ?_
  · intro j low k hk
    rw [lo j low k hk,Int.cast_zero]
  · intro v hv
    have e := clear v hv
    rw [cuts,Polynomial.eval_mul,fromCoeffs_value,fromCoeffs_value] at e
    exact ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩

theorem cuts_space {X : Type} {s : X → Word} {n m L M N d : X → ℕ}
    {p : X → Matrix} {c : X → Cube}
    (hn : Space s (fun x => Bridge.Emit.ones (n x))) (hm : Short s m) (hL : Short s L)
    (hM : Short s M) (hN : Short s N) (hd : Short s d)
    (hp : Walk.Entries s p) (hc : Polar.WeightAccess s c) :
    PolyAccess s (fun x => cuts (n x) (m x) (L x) (M x) (N x) (d x) (p x) (c x)) := by
  have r := hm.succ.radixPow (hn.unaryAdd (Space.unaryConst s 1))
  have b := hM.succ.radixPow ((hn.unaryAdd hn).unaryAdd (Space.unaryConst s 1))
  exact (PolyAccess.ofCoeffs hL
    (f:=fun x => p x (row ((m x+1)^(n x+1)) (L x) (p x))) (ordinary (p:=p) hp r hL)).mul
    (PolyAccess.ofCoeffs hd
      (f:=fun x => c x (u ((M x+1)^(n x+n x+1)) (N x) (d x) (c x))
        (exp ((M x+1)^(n x+n x+1)) (N x) (d x) (c x)))
      (distance (c:=c) hc b hN hd))

end
#print axioms cuts_space
#print axioms cuts_regular
#print axioms cuts_card
end FiniteDrawing.FiniteZero.Sweep.Pick
