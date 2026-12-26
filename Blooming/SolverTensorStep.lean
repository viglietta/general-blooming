import SolverTensorAddress
import SolverPropagation

namespace Bridge.Workspace.Polar
open Finset
noncomputable section

variable {k d B n u i m : ℕ} {W : Cube} {A : ℤ} {T x : ℕ → ℝ}

def Matches (k d : ℕ) (A : ℤ) (W : Cube) (x : ℕ → ℝ) :=
  ∀ i < k, ∀ e < d, (A : ℝ) * x i^e * x i = ∑ j ∈ range d, (W i e j : ℝ) * x i^j

theorem setExp_mon (e : ℕ → ℕ) (x : ℕ → ℝ) (hi : i < k) (j : ℕ) :
    mon k x (setExp e i j) = x i^j * ∏ l ∈ (range k).erase i, x l ^ e l := by
  unfold mon
  rw [← mul_prod_erase _ _ (mem_range.mpr hi)]
  simp only [setExp,↓reduceIte]
  congr 1
  exact prod_congr rfl fun l hl => by simp [(mem_erase.mp hl).1]

theorem inc_mon (e : ℕ → ℕ) (x : ℕ → ℝ) (hi : i < k) :
    mon k x (inc e i) = x i * mon k x e := by
  have a : inc e i = setExp e i (e i+1) := by
    funext j
    by_cases h : j = i <;> simp [inc,setExp,h]
  rw [a,setExp_mon _ _ hi,pow_succ,mon,← mul_prod_erase _ _ (mem_range.mpr hi)]
  ring

theorem next_value (hd : 0 < d) (h : room k d B u (n+1)) (hi : i < k)
    {j : ℕ} (hj : j < d) (T x : ℕ → ℝ) :
    val k d B T x (nextCell k d B u i j) =
      (T i * mon k T (params k d B u)) *
        (x i^j * ∏ l ∈ (range k).erase i, x l ^ coords d u l) := by
  have g := (fits hd h i hj).2.2
  rw [← inc_mon _ T hi,← setExp_mon _ x hi,val]
  congr 1
  · exact prod_congr rfl fun l hl => by rw [(g l (mem_range.mp hl)).1]
  · exact prod_congr rfl fun l hl => by rw [(g l (mem_range.mp hl)).2]

theorem collapse (hd : 0 < d) (h : room k d B u (n+1)) (hi : i < k)
    (ok : Matches k d A W x) (T : ℕ → ℝ) :
    (∑ j ∈ range d, (W i (coords d u i) j : ℝ) *
      val k d B T x (nextCell k d B u i j)) =
    A * (T i * x i) * val k d B T x u := by
  let rest := ∏ l ∈ (range k).erase i, x l ^ coords d u l
  have a : mon k x (coords d u) = x i ^ coords d u i * rest :=
    (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  calc
    _ = (∑ j ∈ range d, (W i (coords d u i) j : ℝ) * x i^j) *
          (T i * mon k T (params k d B u) * rest) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        rw [next_value hd h hi (mem_range.mp hj)]
        unfold rest
        ring
    _ = _ := by
        rw [← ok i hi (coords d u i) (Nat.mod_lt _ hd),val,a]
        ring

#print axioms collapse
end
end Bridge.Workspace.Polar
