import SquareFrame
namespace SaddleShell.Square
noncomputable section
open Set
variable {n : ℕ}

def edge (j : Fin (n+1)) (u p : ℝ) :=
  if j = 0 then arc (3*u) p else (((j.val:ℝ)+u-1)/n,1,p)

theorem continuous_arc : Continuous (fun Z : Point => arc (3*Z.1) Z.2.2) := by
  unfold arc
  apply Continuous.if_le
  · fun_prop
  · apply Continuous.if_le
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · intro z hz
      simp [hz]
  · fun_prop
  · fun_prop
  · intro z hz
    norm_num [hz]

theorem continuous_edge (j : Fin (n+1)) :
    Continuous (fun Z : Point => edge j Z.1 Z.2.2) := by
  by_cases h : j = 0
  · simpa only [edge,h,ite_true] using continuous_arc
  simp only [edge,h,ite_false]
  fun_prop

theorem edge_on (hn : 0 < n) (j : Fin (n+1)) {u p : ℝ}
    (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) : edge j u p ∈ lateral L := by
  rw [edge]
  split
  · exact arc_on (by linarith [hu.1]) (by linarith [hu.2]) hp
  · rename_i h
    rw [sides]
    have hlo : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by exact Nat.pos_of_ne_zero (fun e => h (Fin.ext e)))
    have hup : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
    have pos : (0:ℝ) < n := by positivity
    exact ⟨⟨div_nonneg (by linarith [hu.1]) pos.le,(div_le_one pos).mpr
      (by linarith [hu.2])⟩,⟨zero_le_one,le_rfl⟩,hp,.inr (.inr (.inr rfl))⟩

theorem partition (hn : 0 < n) {x : ℝ} (hx : x ∈ UnitRange) :
    ∃ j : Fin (n+1), j ≠ 0 ∧ ∃ u ∈ UnitRange, ((j.val:ℝ)+u-1)/n = x := by
  have hp : (0:ℝ) < n := by positivity
  have h0 := mul_nonneg hx.1 hp.le
  have h1 := mul_le_of_le_one_left hp.le hx.2
  by_cases h : x*n = n
  · refine ⟨Fin.last n,by simp [Fin.ext_iff,hn.ne'],1,⟨zero_le_one,le_rfl⟩,(div_eq_iff hp.ne').mpr ?_⟩
    rw [h,Fin.val_last]
    ring
  let k := ⌊x*n⌋₊
  have hk : (k:ℝ) ≤ x*n := Nat.floor_le h0
  have ku : x*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kn : k < n := by exact_mod_cast (show (k:ℝ) < n from hk.trans_lt (h1.lt_of_ne h))
  refine ⟨⟨k+1,by omega⟩,by simp [Fin.ext_iff],x*n-k,⟨by linarith,by linarith⟩,
    (div_eq_iff hp.ne').mpr ?_⟩
  simp only [Nat.cast_add,Nat.cast_one]
  ring

def rim (hn : 0 < n) : Rim L (Fin (n+1)) where
  edge := edge
  cont := continuous_edge
  depth := by intro i u p; unfold edge arc; split_ifs <;> rfl
  on i _ _ := edge_on hn i
  full := by
    rintro ⟨x,y,p⟩ h
    obtain ⟨hx,hy,_,hxy⟩ := (sides _).mp h
    change x ∈ UnitRange at hx
    change y ∈ UnitRange at hy
    change x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · refine ⟨0,(y+2)/3,⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
      simp only [edge,ite_true,arc]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
    · refine ⟨0,(1-y)/3,⟨by linarith [hy.2],by linarith [hy.1]⟩,?_⟩
      simp only [edge,ite_true,arc]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
    · refine ⟨0,(2-x)/3,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
      simp only [edge,ite_true,arc]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
    · obtain ⟨j,hj,u,hu,e⟩ := partition hn hx
      exact ⟨j,u,hu,by simp [edge,hj,e]⟩

end
end SaddleShell.Square
