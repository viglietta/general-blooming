import SolverSignTuple

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace Bridge.Workspace.SignHash Finset
open scoped Classical
noncomputable section

structure Candidates (d : ℕ) (f : ℕ → ℝ) (w : ℕ) where
  live : ℕ → Prop
  point : ℕ → ℝ
  nonzero : ∃ i ≤ d, f i ≠ 0
  valid : ∀ i, live i → value d f (point i) = 0
  cover : ∀ a, value d f a = 0 → ∃ i < w, live i ∧ point i = a
  inj : ∀ i j, live i → live j → point i = point j → i = j

namespace Candidates
variable {d w : ℕ} {f : ℕ → ℝ} (c : Candidates d f w)

def code (m i : ℕ) : ℤ :=
  if c.live i then (label d f m (c.point i) : ℤ) else 0

def clash (m i j : ℕ) : Prop :=
  c.live i ∧ c.live j ∧ i ≠ j ∧ c.code m i = c.code m j

theorem good_iff (m : ℕ) : Good d f m ↔ ¬ ∃ i < w, ∃ j < w, c.clash m i j := by
  constructor
  · rintro ok ⟨i,_,j,_,hi,hj,ne,e⟩
    simp only [code,hi,hj,↓reduceIte,Int.ofNat_inj] at e
    exact ne (c.inj i j hi hj (ok (c.valid i hi) (c.valid j hj) e))
  · intro no a ha b hb e
    obtain ⟨i,li,hi,rfl⟩ := c.cover a ha
    obtain ⟨j,lj,hj,rfl⟩ := c.cover b hb
    by_contra ne
    exact no ⟨i,li,j,lj,hi,hj,fun h => ne (congrArg c.point h),by simp [code,hi,hj,e]⟩

def mark (d : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℤ := if Good d f (limit d - k + 1) then 1 else 0

theorem first_good (nz : ∃ i ≤ d, f i ≠ 0) :
    limit d - lastNZ (mark d f) (limit d) + 1 = modulus d f := by
  let k := limit d + 1 - modulus d f
  have hp := modulus_pos d f
  have hl := modulus_le d f
  have lk : k ≤ limit d := by unfold k; omega
  have hit : mark d f k ≠ 0 := by
    rw [mark,show limit d - k + 1 = modulus d f from by unfold k; omega,
      ite_eq_left (modulus_good nz)]
    decide
  have late := lastNZ_max _ _ _ lk hit
  have ok := lastNZ_exists _ _ ⟨k,lk,hit⟩
  have good : Good d f (limit d - lastNZ (mark d f) (limit d) + 1) := by
    by_contra bad
    exact ok (ite_eq_right bad)
  exact le_antisymm (by unfold k at late; omega) (modulus_first nz (Nat.succ_pos _) good)

def marked (j i : ℕ) : Prop := c.live i ∧ c.code (modulus d f) i = (j : ℤ)

theorem match_iff (j i : ℕ) :
    c.marked j i ↔ c.live i ∧ label d f (modulus d f) (c.point i) = j := by
  by_cases h : c.live i <;> simp [marked,code,h]

theorem exists_iff (j : ℕ) :
    occupied d f (modulus d f) j ↔ ∃ i < w, c.marked j i := by
  constructor
  · rintro ⟨a,r,l⟩
    obtain ⟨i,lt,h,rfl⟩ := c.cover a r
    exact ⟨i,lt,(c.match_iff j i).mpr ⟨h,l⟩⟩
  · rintro ⟨i,_,h⟩
    obtain ⟨live,l⟩ := (c.match_iff j i).mp h
    exact ⟨_,c.valid i live,l⟩

def score (j i : ℕ) : ℤ := if c.marked j i then 1 else 0

def index (j : ℕ) := lastNZ (c.score j) w

theorem index_spec {j : ℕ} (ok : occupied d f (modulus d f) j) :
    c.live (c.index j) ∧ c.point (c.index j) = rootAt d f j := by
  obtain ⟨i,lt,h⟩ := (c.exists_iff j).mp ok
  have hit : c.score j i ≠ 0 := by simp [score,h]
  have m : c.marked j (c.index j) := by
    by_contra bad
    exact lastNZ_exists _ _ ⟨i,lt.le,hit⟩ (ite_eq_right bad)
  obtain ⟨live,l⟩ := (c.match_iff j _).mp m
  exact ⟨live,(rootAt_eq c.nonzero (c.valid _ live) l).symm⟩

end Candidates

#print axioms Candidates.index_spec
end
end FiniteDrawing.FiniteZero.Thom
