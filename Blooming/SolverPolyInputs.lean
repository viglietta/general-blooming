import SolverPolyAccess
import SolverPolyMatrixBlock
import SolverThomInteger
import SolverWalkProduct

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity Finset PolyMatrix
noncomputable section

variable {X : Type} {s : X → Word} {d j : X → ℕ} {P : X → Poly} {f : X → ℕ → ℤ}

def fromCoeffs (n : ℕ) (a : ℕ → ℤ) : Poly := block (n+1) (fun i => (a i : ℝ))

theorem fromCoeffs_degree (n : ℕ) (a : ℕ → ℤ) :
    natDegree (fromCoeffs n a) ≤ n := degree_iff.mpr (block_support _ _)

theorem fromCoeffs_ne {n : ℕ} {a : ℕ → ℤ} (h : ∃ i ≤ n, a i ≠ 0) :
    fromCoeffs n a ≠ 0 := by
  obtain ⟨i,hi,ne⟩ := h
  intro z
  have e := congrArg (fun p : Poly => p.coeff i) z
  simp [fromCoeffs,block_coeff,hi,ne] at e

theorem fromCoeffs_value (n : ℕ) (a : ℕ → ℤ) (x : ℝ) :
    (fromCoeffs n a).eval x = value n (fun i => (a i : ℝ)) x := by
  rw [eval_value (fromCoeffs_degree n a),value,value]
  refine sum_congr rfl fun i hi => ?_
  rw [fromCoeffs,block_coeff,ite_eq_left (mem_range.mp hi)]

theorem PolyAccess.ofCoeffs (hd : Short s d) (hf : IntFamily s f) :
    PolyAccess s (fun x => fromCoeffs (d x) (f x)) := by
  let a (x : X) (i : ℕ) := if i < d x+1 then f x i else 0
  refine ⟨a,?_,?_⟩
  · intro Y u x i ctx hi
    exact (ExactInt.cond (hi.lt_bit (hd.succ.lift x ctx))
      (hf x ctx hi) (ExactInt.const u 0)).change fun _ => by simp [a]
  · intro x i
    simp [fromCoeffs,block_coeff,a]

theorem iterated_coeff (p : Poly) (n : ℕ) :
    (fun i => (derivative^[n] p).coeff i) = diff^[n] p.coeff := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih,Function.iterate_succ_apply]; rfl

theorem PolyAccess.derive (hp : PolyAccess s P) (hj : Short s j) :
    PolyAccess s (fun x => derivative^[j x] (P x)) := by
  obtain ⟨a,ha,e⟩ := hp
  refine ⟨fun x => intDiff (a x) (j x),ha.iteratedDerivative hj,?_⟩
  intro x i
  rw [intDiff_cast,show (fun k => (a x k : ℝ)) = (P x).coeff from funext (e x),
    ← iterated_coeff]

#print axioms PolyAccess.ofCoeffs
#print axioms PolyAccess.derive
end
end FiniteDrawing.FiniteZero.Thom
