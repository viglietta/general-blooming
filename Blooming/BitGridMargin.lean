import BitGridScene

namespace FreeNet.BitGrid
open SaddlePolygon SaddlePolygon.Boundary
noncomputable section

def margin (t : ℕ) : ℝ := 1/(128 * ((2:ℝ)^exponent t)^4)

theorem margin_bits (t : ℕ) : Height (7+exponent t*4) (margin t) := by
  have a : Height 7 128 := ⟨128,1,by decide,by decide,by decide,by norm_num⟩
  exact (Height.one.div (a.mul ((Height.two.pow (exponent t)).pow 4))).mono (by omega)

theorem margin_range (t : ℕ) : margin t ∈ Set.Ioo (0:ℝ) (1/100) := by
  have h := one_le_pow₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=exponent t)) (n:=4)
  unfold margin
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

private theorem apply_grid {I : Type} {f : I → ℝ} {K : Set Point} {t : ℕ} (P : Outline K)
    (h : Grid f (exponent t)) (xy : ∀ j : P.Vertex, j.val.1 ∈ Set.range f ∧ j.val.2 ∈ Set.range f) :
    P.Margin (margin t) := by
  obtain ⟨d,pos,lim,g⟩ := h
  let B := (2:ℝ)^exponent t
  have b : 1 ≤ B := one_le_pow₀ (by norm_num)
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast pos
  have dl : (d:ℝ) ≤ B := by unfold B; exact_mod_cast lim
  have single (x : ℝ) (hx : x ∈ Set.range f) : |x| ≤ B ∧ ∃ p : ℤ, (d:ℝ)*x = p := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨p,hp,e⟩ := g i
    refine ⟨?_,p,e⟩
    calc
      |f i| ≤ (d:ℝ) * |f i| := le_mul_of_one_le_left (abs_nonneg _) dp
      _ = |(p:ℝ)| := by rw [← e,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
      _ ≤ B := by unfold B; exact_mod_cast hp
  apply P.grid_margin (D:=d) (B:=B) (by positivity) b _ _ (margin_range t)
  · have le := pow_le_pow_left₀ (Nat.cast_nonneg d : (0:ℝ) ≤ d) dl 2
    have h : 0 < B := by linarith
    apply one_div_le_one_div_of_le (by positivity)
    calc
      16 * B^2 * (d:ℝ)^2 ≤ 16 * B^2 * B^2 := by gcongr
      _ ≤ 128 * B^4 := by nlinarith only [show 0 ≤ B^4 by positivity]
  · exact fun j => ⟨(single _ (xy j).1).1,(single _ (xy j).2).1⟩
  · exact fun j => ⟨(single _ (xy j).1).2,(single _ (xy j).2).2⟩

variable {E F : Type} [Fintype E] [Fintype F]

theorem simultaneous_margin (G : Network E F) (j₀ : F)
    (A : ∀ i : Pin E F, Outline (onLeaf G j₀ i)) :
    (Root.poly E F).Margin (margin (count E F)) ∧ ∀ i, (A i).Margin (margin (count E F)) := by
  have h := scene_grid G j₀ A (fun _ => true)
  constructor
  · exact apply_grid _ h (fun j => ⟨⟨.inr (.inl (j,false)),rfl⟩,⟨.inr (.inl (j,true)),rfl⟩⟩)
  · intro i
    exact apply_grid _ h (fun j =>
      ⟨⟨.inr (.inr (⟨i,j⟩,.x)),rfl⟩,⟨.inr (.inr (⟨i,j⟩,.y)),rfl⟩⟩)

end
end FreeNet.BitGrid
#print axioms FreeNet.BitGrid.simultaneous_margin
