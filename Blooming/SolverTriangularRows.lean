import SolverTriangularLive
import SolverTriangularEquation

namespace Bridge.Workspace.Triangular.Menu
open Complexity FiniteDrawing.FiniteZero
open Rewrite (digits)
noncomputable section

variable {k R D : ℕ} {F : ℕ → (Fin (k+1) → ℝ) → ℝ} {T : ℕ → ℕ → ℕ → ℤ}

theorem append_digits (k H u : ℕ) :
    append (fun i : Fin k => (digits H u i.val : ℝ)) (digits H u k : ℝ) =
      Grid.point Fin.val H u := by
  funext i
  by_cases h : i.val < k
  · simp [append,Grid.point,h]
  · have eq : i.val = k := by omega
    simp [append,Grid.point,eq]

theorem append_degree {f : (Fin (k+1) → ℝ) → ℝ} (deg : Degree D f)
    (n : ℕ) (hi : k < n) : Degree D (fun z : Fin n → ℝ =>
      f (append (fun i : Fin k => z ⟨i.val,i.isLt.trans hi⟩) (z ⟨k,hi⟩))) := by
  let p (j : Fin (k+1)) : Fin n := ⟨j.val,j.isLt.trans_le hi⟩
  have eq (z : Fin n → ℝ) : append (fun i : Fin k => z ⟨i.val,i.isLt.trans hi⟩) (z ⟨k,hi⟩) =
      fun j => z (p j) := by
    funext j
    by_cases h : j.val < k
    · simp [append,p,h]
    · have e : p j = ⟨k,hi⟩ := Fin.ext (by dsimp only [p]; omega)
      simp [append,h,e]
  simp only [eq]
  exact BoxCut.reindex deg p

def fromRows (deg : ∀ j < R, Degree D (F j))
    (ev : ∀ j < R, ∀ H u, F j (Grid.point Fin.val H u) = (T j H u : ℝ)) : Menu k where
  count := R
  deg := D
  eqn j z t := if j < R then F j (append z t) else 0
  grid j H u := if j < R then T j H u else 0
  degree j n h := by
    by_cases lt : j < R
    · simp only [lt,↓reduceIte]
      exact append_degree (deg j lt) n h
    · simp only [lt,↓reduceIte]
      exact (Degree.const _).raise (Nat.zero_le _)
  sample j H u := by
    by_cases lt : j < R
    · simp only [lt,↓reduceIte,append_digits,ev j lt]
    · simp [lt]

theorem root_rows {deg : ∀ j < R, Degree D (F j)}
    {ev : ∀ j < R, ∀ H u, F j (Grid.point Fin.val H u) = (T j H u : ℝ)}
    {z : Fin k → ℝ} {a : ℝ} :
    (fromRows deg ev).Root z a ↔
      ∃ j < R, (∃ t, F j (append z t) ≠ 0) ∧ F j (append z a) = 0 := by
  constructor
  · rintro ⟨j,hj,h⟩
    change j < R at hj
    exact ⟨j,hj,by simpa only [fromRows,hj,↓reduceIte] using h⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,by simpa only [fromRows,hj,↓reduceIte] using h⟩

#print axioms root_rows
end
end Bridge.Workspace.Triangular.Menu
