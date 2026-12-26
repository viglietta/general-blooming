import SolverTriangularAxisTop

namespace Bridge.Workspace.Triangular.LocalAxis
open FiniteDrawing.FiniteZero.Thom Finset
open scoped Classical
noncomputable section

def atLevel (M : ℕ) (g : ℕ → ℕ → ℝ) (t : ℝ) (b : ℕ) := value M (g b) t

def marker (M : ℕ) (g : ℕ → ℕ → ℝ) (b : ℕ) : ℤ :=
  if ∃ u ≤ M, g b u ≠ 0 then 1 else 0

def d (M N : ℕ) (g : ℕ → ℕ → ℝ) := lastNZ (marker M g) N

theorem atLevel_cont (M : ℕ) (g : ℕ → ℕ → ℝ) (b : ℕ) :
    Continuous (fun t => atLevel M g t b) := value_cont _ _

theorem d_le (M N : ℕ) (g : ℕ → ℕ → ℝ) : d M N g ≤ N := lastNZ_le _ _

variable {M N : ℕ} {g : ℕ → ℕ → ℝ}

theorem d_max {b u : ℕ} (hb : b ≤ N) (hu : u ≤ M) (ne : g b u ≠ 0) :
    b ≤ d M N g := by
  have nz : ∃ i ≤ M, g b i ≠ 0 := ⟨u,hu,ne⟩
  exact lastNZ_max (marker M g) N b hb (by simp [marker,nz])

theorem d_live (nz : Live M N g) : ∃ u ≤ M, g (d M N g) u ≠ 0 := by
  obtain ⟨b,hb,live⟩ := nz
  have ok : marker M g (d M N g) ≠ 0 :=
    lastNZ_exists _ _ ⟨b,hb,by simp [marker,live]⟩
  exact by_contra fun no => ok (ite_eq_right no)

theorem trim (M N : ℕ) (g : ℕ → ℕ → ℝ) (t y : ℝ) :
    value (d M N g) (atLevel M g t) y = Extremum.twoValue N M g t y := by
  simp only [Extremum.twoValue,atLevel,value]
  apply sum_subset (range_mono (Nat.succ_le_succ (d_le M N g)))
  intro b hb out
  have lt := le_of_not_gt (mt mem_range.mpr out)
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro i hi
  have z : g b i = 0 := by
    by_contra ne
    have le := d_max (Nat.le_of_lt_succ (mem_range.mp hb)) (Nat.le_of_lt_succ (mem_range.mp hi)) ne
    omega
  rw [z,zero_mul]

#print axioms d_live
#print axioms trim
end
end Bridge.Workspace.Triangular.LocalAxis
