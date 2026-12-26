import SolverTriangularGrid
import SolverTensorSpace

namespace Bridge.Workspace.Triangular
open Complexity Rewrite FiniteDrawing.FiniteZero
noncomputable section

def prev (i : ℕ) (z : ℕ → ℝ) (j : Fin i) := z j.val

structure Menu (i : ℕ) where
  count : ℕ
  deg : ℕ
  eqn : ℕ → (Fin i → ℝ) → ℝ → ℝ
  grid : ℕ → ℕ → ℕ → ℤ
  degree : ∀ j (k : ℕ) (hi : i < k), Degree deg (fun v : Fin k → ℝ =>
    eqn j (fun l => v ⟨l.val,l.isLt.trans hi⟩) (v ⟨i,hi⟩))
  sample : ∀ j H t,
    eqn j (fun l => (digits H t l.val : ℝ)) (digits H t i : ℝ) = (grid j H t : ℝ)

namespace Menu
variable {i : ℕ} {X : Type} {s : X → Word} {r : X → ℕ}
    {m n : ∀ x, Menu (r x)}

def Root (M : Menu i) (z : Fin i → ℝ) (t : ℝ) :=
  ∃ j < M.count, (∃ v, M.eqn j z v ≠ 0) ∧ M.eqn j z t = 0

structure Read (s : X → Word) (m : ∀ x, Menu (r x)) : Prop where
  count : Short s (fun x => (m x).count)
  degree : Short s (fun x => (m x).deg)
  sample : Polar.WeightAccess s (fun x => (m x).grid)

def union (M N : Menu i) : Menu i where
  count := M.count + N.count
  deg := M.deg + N.deg
  eqn j := if j < M.count then M.eqn j else N.eqn (j-M.count)
  grid j := if j < M.count then M.grid j else N.grid (j-M.count)
  degree j k hi := by
    by_cases h : j < M.count
    · simp only [h,↓reduceIte]
      exact (M.degree j k hi).raise (Nat.le_add_right _ _)
    · simp only [h,↓reduceIte]
      exact (N.degree (j-M.count) k hi).raise (Nat.le_add_left _ _)
  sample j H t := by
    by_cases h : j < M.count
    · simpa only [h,↓reduceIte] using M.sample j H t
    · simpa only [h,↓reduceIte] using N.sample (j-M.count) H t

theorem root_union {M N : Menu i} {z : Fin i → ℝ} {t : ℝ} :
    (union M N).Root z t ↔ M.Root z t ∨ N.Root z t := by
  constructor
  · rintro ⟨j,hj,ok⟩
    change j < M.count + N.count at hj
    by_cases h : j < M.count
    · exact .inl ⟨j,h,by simpa only [union,h,↓reduceIte] using ok⟩
    · exact .inr ⟨j-M.count,by omega,by simpa only [union,h,↓reduceIte] using ok⟩
  · rintro (⟨j,hj,ok⟩|⟨j,hj,ok⟩)
    · exact ⟨j,hj.trans_le (Nat.le_add_right _ _),by simpa only [union,hj,↓reduceIte] using ok⟩
    · exact ⟨M.count+j,Nat.add_lt_add_left hj _,by simpa [union] using ok⟩

theorem Read.union (a : Read s m) (b : Read s n) : Read s (fun x => (m x).union (n x)) := by
  refine ⟨a.count.add b.count,a.degree.add b.degree,?_⟩
  intro Y v x j H t ctx hj hH ht
  have left := a.count.lift x ctx
  apply (ExactInt.cond (hj.lt_bit left) (a.sample x ctx hj hH ht)
    (b.sample x ctx (hj.sub left) hH ht)).change
  intro y
  by_cases h : j y < (m (x y)).count <;> simp [Menu.union,h]

#print axioms root_union
#print axioms Read.union
end Menu
end
end Bridge.Workspace.Triangular
