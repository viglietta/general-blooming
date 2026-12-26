import ShellReferenceCycle

namespace SaddleShell
noncomputable section
open Set
namespace LeafRef

variable {ι : Type*} (H : Ports ι) (i : ι) {n : ℕ} {q x u v p : ℝ}

def step (n : ℕ) (q : ℝ) :=
  ((q-1) + ((n:ℝ)-2)*(min q 2-1))/(2*((n:ℝ)-1))

def topX (n : ℕ) (q : ℝ) := H.b i - (H.b i-H.a i)*step n q

theorem topX_cont (n : ℕ) : Continuous (topX H i n) := by unfold topX step; fun_prop

theorem topX_start (n : ℕ) : topX H i n 1 = H.b i := by
  norm_num [topX,step]

theorem topX_finish (hn : 2 ≤ n) : topX H i n ((n:ℝ)+1) = H.a i := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : step n ((n:ℝ)+1) = 1 := by
    unfold step
    rw [min_eq_right (by linarith : (2:ℝ) ≤ n+1)]
    exact (div_eq_iff (by linarith : 2*((n:ℝ)-1) ≠ 0)).mpr (by ring)
  rw [topX,he]; ring

theorem topX_corner (hn : 2 ≤ n) : topX H i n 2 = (H.a i + H.b i)/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : step n 2 = 1/2 := by
    unfold step
    rw [min_self]
    exact (div_eq_iff (by linarith : 2*((n:ℝ)-1) ≠ 0)).mpr (by ring)
  rw [topX,he]; ring

theorem topX_anti (hn : 2 ≤ n) : StrictAnti (topX H i n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  intro a b hab
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr (H.length i))
  unfold step
  exact div_lt_div_of_pos_right
    (add_lt_add_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (min_le_min_right _ hab.le) _) (by linarith))) (by linarith)

theorem topX_in (hn : 2 ≤ n) (hq : q ∈ Icc (1:ℝ) (n+1)) :
    topX H i n q ∈ Icc (H.a i) (H.b i) := by
  have hh := (topX_anti H i hn).antitone
  exact ⟨(topX_finish H i hn).symm.le.trans (hh hq.2),
    (hh hq.1).trans (topX_start H i n).le⟩

theorem topX_onto (hn : 2 ≤ n) (hx : x ∈ Icc (H.a i) (H.b i)) :
    ∃ q ∈ Icc (1:ℝ) (n+1), topX H i n q = x := by
  apply intermediate_value_Icc' (by simp : (1:ℝ) ≤ n+1) (topX_cont H i n).continuousOn
  rw [topX_finish H i hn,topX_start]
  exact hx

def top (n : ℕ) (q p : ℝ) : Point :=
  (topX H i n q,1+H.tent i (topX H i n q),p)

theorem top_inj (hn : 2 ≤ n) :
    top H i n u p = top H i n v p ↔ u = v :=
  ⟨fun he => (topX_anti H i hn).injective (congrArg Prod.fst he),fun he => by rw [he]⟩

theorem attached (hu : u ∈ UnitRange) :
    (H.attach i u p).1 ∈ Icc (H.a i) (H.b i) := by
  simp only [Ports.attach]
  constructor <;> nlinarith [hu.1,hu.2,H.length i]

theorem attach_onto (hx : x ∈ Icc (H.a i) (H.b i)) (p : ℝ) :
    ∃ u ∈ UnitRange, H.attach i u p = (x,1,p) := by
  have hd := sub_pos.mpr (H.length i)
  let u := (x-H.a i)/(H.b i-H.a i)
  have hu : u*(H.b i-H.a i) = x-H.a i := div_mul_cancel₀ _ hd.ne'
  exact ⟨u,⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (by linarith [hx.2])⟩,Prod.ext (by
      simp only [Ports.attach]; linarith) rfl⟩

theorem attach_inj :
    H.attach i u p = H.attach i v p ↔ u = v := by
  constructor
  · intro he
    have h := congrArg Prod.fst he
    simp only [Ports.attach] at h
    apply mul_right_cancel₀ (sub_pos.mpr (H.length i)).ne'
    linarith
  · rintro rfl; rfl

theorem crossing (hn : 2 ≤ n) (hq : q ∈ Icc (1:ℝ) (n+1)) :
    H.attach i u p = top H i n q p ↔
      (q = 1 ∧ u = 1) ∨ (q = (n:ℝ)+1 ∧ u = 0) := by
  constructor
  · intro he
    have hx := topX_in H i hn hq
    have hy := congrArg (fun Z : Point => Z.2.1) he
    have hz := congrArg Prod.fst he
    simp only [Ports.attach,top] at hy hz
    have ht : ¬0 < H.tent i (topX H i n q) := by linarith
    rw [H.tent_pos] at ht
    rcases eq_or_lt_of_le hx.1 with h|h
    · refine .inr ⟨(topX_anti H i hn).injective (h.symm.trans (topX_finish H i hn).symm),?_⟩
      apply mul_right_cancel₀ (sub_pos.mpr (H.length i)).ne'
      linarith
    · have hb := le_antisymm hx.2 (le_of_not_gt (fun ht' => ht ⟨h,ht'⟩))
      refine .inl ⟨(topX_anti H i hn).injective (hb.trans (topX_start H i n).symm),?_⟩
      apply mul_right_cancel₀ (sub_pos.mpr (H.length i)).ne'
      linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [Ports.attach,top,topX_start,Ports.tent,min_eq_right (sub_nonneg.mpr (H.length i).le)]
    · simp [Ports.attach,top,topX_finish H i hn,Ports.tent,min_eq_left (sub_nonneg.mpr (H.length i).le)]

end LeafRef
end
end SaddleShell
