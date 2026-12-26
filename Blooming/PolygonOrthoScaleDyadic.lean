import PolygonOrthoScaleBound
import BitThickScale

noncomputable section
namespace SaddlePolygon.Ortho
open FreeNet BitGrid Boundary

theorem dominates (t : ℕ) : (t+20)*47 ≤ exponent t := by
  have a : stepCost (t+20) ≤ maxCost t :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b : coordCost t ≤ exponent t :=
    Nat.le_mul_of_pos_left _ (by unfold cardCost; omega)
  have h (n : ℕ) : n*47 ≤ stepCost n := by unfold stepCost; omega
  have e (n m : ℕ) : n ≤ moveCost n m := by unfold moveCost; omega
  exact (h _).trans (a.trans ((e _ _).trans b))

variable {E V : Type} [Fintype E] [Fintype V]

theorem dyadic_far (E V : Type) [Fintype E] [Fintype V] :
    100 * margin (count E V) < (rho E V)^47 := by
  let t := count E V
  let b := (2:ℝ)^exponent t
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have sz : 0 < size E V := by linarith [(size_bounds E V).1]
  have a := abs_bound (size_height (E:=E) (F:=V))
  rw [abs_of_pos sz] at a
  have power : size E V ^ 47 ≤ b := by
    apply (pow_le_pow_left₀ sz.le a 47).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (dominates t)
  change 100*(1/(128*b^4)) < (1/size E V)^47
  rw [one_div_pow,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (pow_pos sz 47)]
  have upper : b ≤ b^4 := le_self_pow₀ hb (by decide)
  linarith

theorem base_height_diff {B : ℝ} (h : Bounded (Root.poly E V) B)
    (i j : (Root.poly E V).Vertex) : |heightBase E V i.val - heightBase E V j.val| ≤ 4*B := by
  let r := rho E V
  have m : r^10 ≤ 1 := pow_le_one₀ (tiny E V).pos.le (by linarith [(tiny E V).tiny])
  change |(1/r^3+r^10*(i.val.1-i.val.2)) - (1/r^3+r^10*(j.val.1-j.val.2))| ≤ _
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos (tiny E V).pos 10)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) m)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h i).1,abs_le.mp (h i).2,
    abs_le.mp (h j).1,abs_le.mp (h j).2]

variable (G : Network E V) (j₀ : V) (A : Outlines G j₀)

theorem dyadic_scale : Scale G j₀ A (margin (count E V)) := by
  let t := count E V
  let b := (2:ℝ)^exponent t
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  let a : E → Bool := fun _ => true
  obtain ⟨d,pos,lim,g⟩ := scene_grid G j₀ A a
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast pos
  have dl : (d:ℝ) ≤ b := by unfold b; exact_mod_cast lim
  have ht : (0:ℝ) < d := by linarith
  have single (i : Labels G j₀ A) : |scene G j₀ A a i| ≤ b ∧
      ∃ z : ℤ, (d:ℝ)*scene G j₀ A a i = z := by
    obtain ⟨p,hp,e⟩ := g i
    refine ⟨?_,p,e⟩
    calc
      |scene G j₀ A a i| ≤ (d:ℝ)*|scene G j₀ A a i| :=
        le_mul_of_one_le_left (abs_nonneg _) dp
      _ = |(p:ℝ)| := by rw [← e,abs_mul,abs_of_pos ht]
      _ ≤ b := by unfold b; exact_mod_cast hp
  refine ⟨?_,?_,dyadic_far _ _⟩
  · have bounds : Bounded (Root.poly E V) b := fun j =>
      ⟨(single (.inr (.inl (j,false)))).1,(single (.inr (.inl (j,true)))).1⟩
    exact bound_margin _ (graph_base E V) hb bounds (base_height_diff bounds) ht dl
      (fun j => ⟨(single (.inr (.inl (j,false)))).2,(single (.inr (.inl (j,true)))).2⟩)
      (margin_range t) le_rfl
  · intro i
    have h (j : (A i).Vertex) : |heightLeaf i j.val| ≤ b := by
      unfold heightLeaf
      cases side i
      · exact (single (.inr (.inr (⟨i,j⟩,.ox)))).1
      · exact (single (.inr (.inr (⟨i,j⟩,.oy)))).1
    have diff (j k : (A i).Vertex) : |heightLeaf i j.val - heightLeaf i k.val| ≤ 4*b := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (h j),abs_le.mp (h k),hb]
    exact bound_margin (A i) (graph_leaf i) hb
      (fun j => ⟨(single (.inr (.inr (⟨i,j⟩,.x)))).1,
        (single (.inr (.inr (⟨i,j⟩,.y)))).1⟩)
      diff ht dl
      (fun j => ⟨(single (.inr (.inr (⟨i,j⟩,.x)))).2,
        (single (.inr (.inr (⟨i,j⟩,.y)))).2⟩)
      (margin_range t) le_rfl

#print axioms SaddlePolygon.Ortho.dyadic_scale
end SaddlePolygon.Ortho
