import ShellAssembly

namespace SaddleShell
noncomputable section
open Set

def box3 : Set Point := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def boxSurface : Set Point :=
  {P | P ∈ box3 ∧ (P.1 = 0 ∨ P.1 = 1 ∨ P.2.1 = 0 ∨ P.2.1 = 1 ∨ P.2.2 = 0 ∨ P.2.2 = 1)}

theorem box3_compact : IsCompact box3 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem boxSurface_compact : IsCompact boxSurface := by
  have h1 : Continuous (fun P : Point => P.1) := continuous_fst
  have h2 : Continuous (fun P : Point => P.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun P : Point => P.2.2) := continuous_snd.comp continuous_snd
  exact box3_compact.inter_right ((isClosed_eq h1 continuous_const).union
    ((isClosed_eq h1 continuous_const).union ((isClosed_eq h2 continuous_const).union
      ((isClosed_eq h2 continuous_const).union ((isClosed_eq h3 continuous_const).union
        (isClosed_eq h3 continuous_const))))))

structure Ports (ι : Type*) where
  a : ι → ℝ
  b : ι → ℝ
  left : ∀ i, 0 < a i
  length : ∀ i, a i < b i
  right : ∀ i, b i < 1
  disjoint : ∀ i j, i ≠ j → b i < a j ∨ b j < a i

namespace Ports
variable {ι : Type*} (H : Ports ι) {x y z : ℝ} {i j : ι}

def tent (i : ι) (x : ℝ) := max 0 (min (x-H.a i) (H.b i-x))

theorem tent_nonneg (i : ι) (x : ℝ) : 0 ≤ H.tent i x := le_max_left _ _

theorem tent_continuous (i : ι) : Continuous (H.tent i) := by
  unfold tent
  fun_prop

theorem tent_pos : 0 < H.tent i x ↔ H.a i < x ∧ x < H.b i := by
  simp [tent,lt_min_iff]

theorem unique_port (hi : x ∈ Icc (H.a i) (H.b i)) (hj : x ∈ Icc (H.a j) (H.b j)) :
    i = j := by
  by_contra h
  rcases H.disjoint i j h with hl | hr
  · linarith [hi.2,hj.1]
  · linarith [hj.2,hi.1]

def block : Option ι → Set Point
  | none => box3
  | some i => {P | P.1 ∈ Icc (H.a i) (H.b i) ∧ P.2.1 ∈ Icc 1 (1+H.tent i P.1) ∧
                         P.2.2 ∈ Icc (0:ℝ) 1}

theorem closed_block (m : Option ι) : IsClosed (H.block m) := by
  cases m with
  | none => exact box3_compact.isClosed
  | some i =>
    have h1 : Continuous (fun P : Point => P.1) := continuous_fst
    have h2 : Continuous (fun P : Point => P.2.1) := continuous_fst.comp continuous_snd
    have h3 : Continuous (fun P : Point => P.2.2) := continuous_snd.comp continuous_snd
    exact (isClosed_Icc.preimage h1).inter (((isClosed_le continuous_const h2).inter
      (isClosed_le h2 (continuous_const.add ((H.tent_continuous i).comp h1)))).inter
      (isClosed_Icc.preimage h3))

theorem seam {P : Point} (h : P ∈ H.block (some i)) :
    P ∈ H.block none ↔ P.2.1 = 1 := by
  change P.1 ∈ Icc (H.a i) (H.b i) ∧ P.2.1 ∈ Icc 1 (1+H.tent i P.1) ∧
    P.2.2 ∈ Icc (0:ℝ) 1 at h
  constructor
  · intro hh
    exact le_antisymm hh.2.1.2 h.2.1.1
  · intro he
    exact ⟨⟨(H.left i).le.trans h.1.1,h.1.2.trans (H.right i).le⟩,
      ⟨by linarith,he.le⟩,h.2.2⟩

variable [Fintype ι]

def roof (x : ℝ) := 1 + ∑ i, H.tent i x

theorem roof_continuous : Continuous H.roof :=
  continuous_const.add (continuous_finsetSum _ (fun i _ => H.tent_continuous i))

theorem roof_ge (x : ℝ) : 1 ≤ H.roof x :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => H.tent_nonneg i x))

theorem roof_pos (x : ℝ) : 0 < H.roof x := zero_lt_one.trans_le (H.roof_ge x)

theorem roof_on_port (hi : x ∈ Icc (H.a i) (H.b i)) : H.roof x = 1+H.tent i x := by
  unfold roof
  rw [Finset.sum_eq_single i]
  · intro j _ h
    apply le_antisymm _ (H.tent_nonneg j x)
    by_contra! h'
    obtain ⟨hl,hr⟩ := H.tent_pos.mp h'
    exact h (H.unique_port ⟨hl.le,hr.le⟩ hi)
  · simp

theorem roof_high (hy : 1 < H.roof x) : ∃ i, x ∈ Ioo (H.a i) (H.b i) := by
  by_contra! h
  have hs : ∀ i, H.tent i x = 0 := by
    intro i
    apply le_antisymm _ (H.tent_nonneg i x)
    by_contra! h'
    exact h i (H.tent_pos.mp h')
  simp [roof,hs] at hy

def body : Set Point :=
  {P | P.1 ∈ Icc (0:ℝ) 1 ∧ P.2.1 ∈ Icc 0 (H.roof P.1) ∧ P.2.2 ∈ Icc (0:ℝ) 1}

def exterior : Set Point :=
  {P | P ∈ H.body ∧
    (P.1 = 0 ∨ P.1 = 1 ∨ P.2.1 = 0 ∨ P.2.1 = H.roof P.1 ∨ P.2.2 = 0 ∨ P.2.2 = 1)}

theorem cover : H.body = ⋃ m, H.block m := by
  ext ⟨x,y,z⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx,hy,hz⟩
    change y ∈ Icc 0 (H.roof x) at hy
    rcases le_or_gt y 1 with h|h
    · exact ⟨none,hx,⟨hy.1,h⟩,hz⟩
    obtain ⟨i,h1,h2⟩ := H.roof_high (h.trans_le hy.2)
    have hi : x ∈ Icc (H.a i) (H.b i) := ⟨h1.le,h2.le⟩
    exact ⟨some i,hi,⟨h.le,hy.2.trans_eq (H.roof_on_port hi)⟩,hz⟩
  · rintro ⟨_|i,hx,hy,hz⟩
    · exact ⟨hx,⟨hy.1,hy.2.trans (H.roof_ge x)⟩,hz⟩
    · exact ⟨⟨(H.left i).le.trans hx.1,hx.2.trans (H.right i).le⟩,
        ⟨zero_le_one.trans hy.1,hy.2.trans_eq (H.roof_on_port hx).symm⟩,hz⟩

def warp (P : Point) : Point := (P.1,P.2.1*H.roof P.1,P.2.2)

theorem warp_continuous : Continuous H.warp := by
  unfold warp
  have hr := H.roof_continuous
  fun_prop

theorem warp_injective : Function.Injective H.warp := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp only [warp,Prod.mk.injEq] at h
  obtain ⟨rfl,he,rfl⟩ := h
  rw [mul_right_cancel₀ (H.roof_pos x).ne' he]

theorem warp_box : H.warp '' box3 = H.body := by
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨u,v,w⟩,⟨hu,hv,hw⟩,h⟩
    simp only [warp,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨hu,⟨mul_nonneg hv.1 (H.roof_pos u).le,
      mul_le_of_le_one_left (H.roof_pos u).le hv.2⟩,hw⟩
  · rintro ⟨hx,hy,hz⟩
    refine ⟨(x,y/H.roof x,z),⟨hx,⟨div_nonneg hy.1 (H.roof_pos x).le,
      (div_le_one (H.roof_pos x)).mpr hy.2⟩,hz⟩,?_⟩
    simp [warp,div_mul_cancel₀ _ (H.roof_pos x).ne']

theorem warp_surface : H.warp '' boxSurface = H.exterior := by
  ext P
  constructor
  · rintro ⟨A,⟨ha,hb⟩,rfl⟩
    refine ⟨H.warp_box ▸ (show H.warp A ∈ H.warp '' box3 from ⟨A,ha,rfl⟩),?_⟩
    simp only [warp]
    rcases hb with h|h|h|h|h|h <;> simp [h]
  · rintro ⟨ha,hb⟩
    rw [← H.warp_box] at ha
    obtain ⟨A,hA,rfl⟩ := ha
    refine ⟨A,⟨hA,?_⟩,rfl⟩
    have hh := (H.roof_pos A.1).ne'
    simp only [warp] at hb
    rcases hb with h|h|h|h|h|h
    · exact Or.inl h
    · simp [h]
    · simp [(mul_eq_zero.mp h).resolve_right hh]
    · have he : A.2.1 = 1 := mul_right_cancel₀ hh (h.trans (one_mul _).symm)
      simp [he]
    · simp [h]
    · simp [h]

end Ports
end
end SaddleShell
