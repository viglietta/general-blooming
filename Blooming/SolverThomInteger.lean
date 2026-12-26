import SolverThomSigns
import SolverIntFamily

namespace FiniteDrawing.FiniteZero.Thom
open Finset

def intDiff (f : ℕ → ℤ) (j i : ℕ) : ℤ :=
  f (i+j) * ∏ k ∈ range j, ((i+k+1 : ℕ) : ℤ)

theorem iterate_diff (f : ℕ → ℝ) (j i : ℕ) :
    (diff^[j] f) i = f (i+j) * ∏ k ∈ range j, ((i+k+1 : ℕ) : ℝ) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih,diff,prod_range_succ,Nat.add_assoc i j 1]
    ring

theorem intDiff_cast (f : ℕ → ℤ) (j i : ℕ) :
    (intDiff f j i : ℝ) = (diff^[j] (fun k => (f k : ℝ))) i := by
  rw [iterate_diff,intDiff,Int.cast_mul,Int.cast_prod]
  simp only [Int.cast_natCast]

theorem jet_integer (d : ℕ) (f : ℕ → ℤ) (j : ℕ) (x : ℝ) :
    jet d (fun k => (f k : ℝ)) j x =
      value (d-j) (fun i => (intDiff f j i : ℝ)) x := by
  simp only [jet,intDiff_cast]

noncomputable def signed (x : ℝ) : ℤ := (sign x : ℤ) - 1

theorem signed_eq (x : ℝ) :
    signed x = if x < 0 then -1 else if x = 0 then 0 else 1 := by
  unfold signed sign
  split_ifs <;> norm_num

theorem ternary (x : ℝ) : signed x = -1 ∨ signed x = 0 ∨ signed x = 1 := by
  rw [signed_eq]
  split_ifs <;> simp

theorem signed_eq_iff (x y : ℝ) : signed x = signed y ↔ sign x = sign y := by
  simp [signed]

theorem signed_integer (d : ℕ) (f : ℕ → ℤ) (j : ℕ) (x : ℝ) :
    signed (jet d (fun k => (f k : ℝ)) j x) =
      signed (∑ i ∈ range (d-j+1), (intDiff f j i : ℝ) * x^i) := by rw [jet_integer,value]

theorem integer_separate {d : ℕ} {f : ℕ → ℤ} {a b : ℝ} (nz : ∃ i ≤ d, f i ≠ 0)
    (ha : value d (fun i => (f i : ℝ)) a = 0) (hb : value d (fun i => (f i : ℝ)) b = 0)
    (ne : a ≠ b) : ∃ j, 1 ≤ j ∧ j ≤ d ∧
      signed (value (d-j) (fun i => (intDiff f j i : ℝ)) a) ≠
      signed (value (d-j) (fun i => (intDiff f j i : ℝ)) b) := by
  obtain ⟨i,hi,h⟩ := nz
  obtain ⟨j,p,l,e⟩ := separate ⟨i,hi,Int.cast_ne_zero.mpr h⟩ ha hb ne
  exact ⟨j,p,l,by rwa [← jet_integer,← jet_integer,Ne,signed_eq_iff]⟩

end FiniteDrawing.FiniteZero.Thom

namespace Bridge.Workspace.IntFamily
open Complexity FiniteDrawing.FiniteZero.Thom

theorem iteratedDerivative {X : Type} {s : X → Word} {f : X → ℕ → ℤ} {j : X → ℕ}
    (hf : IntFamily s f) (hj : Short s j) : IntFamily s (fun x => intDiff (f x) (j x)) := by
  intro Y u x i ctx hi
  have k := hj.lift x ctx
  have factors : IntFamily u (fun y t => ((i y + t + 1 : ℕ) : ℤ)) := by
    intro Z v y t hy ht
    exact ((hi.lift y hy).add ht).succ.exactInt
  exact (hf x ctx (hi.add k)).mul (factors.prod k)

#print axioms iteratedDerivative
#print axioms integer_separate
end Bridge.Workspace.IntFamily
