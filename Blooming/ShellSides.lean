import ShellFamily

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {L : ι → Side} {P : Point}

def SliceOpen (D : Set Point) (P : Point) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y, |x-P.1| < δ → |y-P.2.1| < δ → (x,y,P.2.2) ∈ D

theorem slice_open_not_lateral (ho : SliceOpen (cell L) P) : P ∉ lateral L := by
  obtain ⟨δ,hδ,h⟩ := ho
  rintro ⟨_,i,hi⟩
  have hu : ∀ r : ℝ, r^2 ≤ 1 → |(P.1+δ/2*r)-P.1| < δ ∧ |(P.2.1+δ/2*r)-P.2.1| < δ := by
    intro r hr
    have ha : |r| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have hh : |δ/2*r| < δ := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ δ/2)]
      exact (mul_le_of_le_one_right (by positivity) ha).trans_lt (by linarith)
    simpa using hh
  have hx := (hu (L i).a (by nlinarith [(L i).unit,sq_nonneg (L i).b])).1
  have hy := (hu (L i).b (by nlinarith [(L i).unit,sq_nonneg (L i).a])).2
  have hh : 0 ≤ (L i).slack (P.1+δ/2*(L i).a) (P.2.1+δ/2*(L i).b) P.2.2 :=
    (h _ _ hx hy).2 i
  unfold Side.slack at hi hh
  linarith [congrArg (fun z => z*δ) (L i).unit]

theorem slice_open_of_strict [Fintype ι] [Nonempty ι] (hp : P ∈ cell L)
    (hn : P ∉ lateral L) : SliceOpen (cell L) P := by
  let f := fun i => (L i).slack P.1 P.2.1 P.2.2
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hh : 0 < f i := lt_of_le_of_ne (hp.2 i) (fun he => hn ⟨hp,i,he.symm⟩)
  refine ⟨f i/2,by positivity,fun x y hx hy => ⟨hp.1,fun j => ?_⟩⟩
  have hx' : |(L j).a*(x-P.1)| < f i/2 := by
    have h1 : |(L j).a| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [(L j).unit,sq_nonneg (L j).b]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hx
  have hy' : |(L j).b*(y-P.2.1)| < f i/2 := by
    have h1 : |(L j).b| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [(L j).unit,sq_nonneg (L j).a]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hy
  have hj : f i ≤ (L j).slack P.1 P.2.1 P.2.2 := h j (Finset.mem_univ _)
  change 0 ≤ (L j).slack x y P.2.2
  unfold Side.slack at hj ⊢
  linarith [(abs_lt.mp hx').2,(abs_lt.mp hy').2]

namespace Ports
variable {H : Ports ι} {i : ι} {m : Option ι}

theorem interior_root (hx : P.1 ∈ Ioo (0:ℝ) 1) (hy : P.2.1 ∈ Ioo (0:ℝ) 1)
    (hp : P.2.2 ∈ UnitRange) : SliceOpen box3 P := by
  refine ⟨min (min P.1 (1-P.1)) (min P.2.1 (1-P.2.1)),
    lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (lt_min hy.1 (sub_pos.mpr hy.2)),?_⟩
  intro x y h1 h2
  simp only [lt_min_iff,abs_lt] at h1 h2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hp⟩

theorem interior_leaf (hp : P ∈ H.block (some i))
    (hy : 1 < P.2.1) (ht : P.2.1 < 1+H.tent i P.1) : SliceOpen (H.block (some i)) P := by
  have hm : P.2.1-1 < min (P.1-H.a i) (H.b i-P.1) := by
    have hh : P.2.1-1 < H.tent i P.1 := by linarith
    exact (lt_max_iff.mp hh).resolve_left (by linarith)
  have h1 := (lt_min_iff.mp hm).1
  have h2 := (lt_min_iff.mp hm).2
  let δ := min (P.2.1-1) ((min (P.1-H.a i) (H.b i-P.1)-(P.2.1-1))/3)
  have hd : 0 < δ := lt_min (sub_pos.mpr hy) (div_pos (sub_pos.mpr hm) (by norm_num))
  have he : δ ≤ P.2.1-1 := min_le_left _ _
  have hf : δ ≤ (min (P.1-H.a i) (H.b i-P.1)-(P.2.1-1))/3 := min_le_right _ _
  have hg : 3*δ ≤ P.1-H.a i-(P.2.1-1) := by
    linarith [min_le_left (P.1-H.a i) (H.b i-P.1)]
  have hh : 3*δ ≤ H.b i-P.1-(P.2.1-1) := by
    linarith [min_le_right (P.1-H.a i) (H.b i-P.1)]
  refine ⟨δ,hd,?_⟩
  intro x y hx hy'
  rw [abs_lt] at hx hy'
  have hu : y-1 ≤ min (x-H.a i) (H.b i-x) := le_min (by linarith) (by linarith)
  have hv : y-1 ≤ H.tent i x := hu.trans (le_max_right _ _)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hp.2.2⟩

variable [Fintype ι]

theorem open_box_interior (ho : SliceOpen (H.block m) P) :
    0 < P.1 ∧ P.1 < 1 ∧ 0 < P.2.1 ∧ P.2.1 < H.roof P.1 := by
  obtain ⟨δ,hδ,h⟩ := ho
  have hb : ∀ x y, |x-P.1| < δ → |y-P.2.1| < δ → (x,y,P.2.2) ∈ H.body := by
    intro x y hx hy
    rw [H.cover]
    exact mem_iUnion.mpr ⟨m,h x y hx hy⟩
  have hx : |P.1-P.1| < δ := by simpa using hδ
  have hy : |P.2.1-P.2.1| < δ := by simpa using hδ
  have h1 := (hb (P.1-δ/2) P.2.1 (by rw [abs_lt]; constructor <;> linarith) hy).1.1
  have h2 := (hb (P.1+δ/2) P.2.1 (by rw [abs_lt]; constructor <;> linarith) hy).1.2
  have h3 := (hb P.1 (P.2.1-δ/2) hx (by rw [abs_lt]; constructor <;> linarith)).2.1.1
  have h4 := (hb P.1 (P.2.1+δ/2) hx (by rw [abs_lt]; constructor <;> linarith)).2.1.2
  dsimp only at h1 h2 h3 h4
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem hidden_lateral (hp : P ∈ H.block m) (hn : P ∉ H.exterior)
    (hl : ¬ SliceOpen (H.block m) P) :
    ∃ i, (m = none ∨ m = some i) ∧ P.1 ∈ Ioo (H.a i) (H.b i) ∧ P.2.1 = 1 := by
  cases m with
  | none =>
    rw [root_exterior hp] at hn
    push Not at hn
    have hx : P.1 ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm hn.2.2.1),
      lt_of_le_of_ne hp.1.2 hn.2.2.2.1⟩
    have hy : P.2.1 = 1 := by
      apply le_antisymm hp.2.1.2
      by_contra! h
      exact hl (interior_root hx ⟨lt_of_le_of_ne hp.2.1.1 (Ne.symm hn.2.2.2.2.1),h⟩ hp.2.2)
    obtain ⟨i,hi⟩ := hn.2.2.2.2.2 hy
    exact ⟨i,.inl rfl,hi,hy⟩
  | some i =>
    have hh := hn
    rw [leaf_exterior hp] at hh
    push Not at hh
    have hy : P.2.1 = 1 := by
      apply le_antisymm _ hp.2.1.1
      by_contra! h
      exact hl (interior_leaf hp h (lt_of_le_of_ne hp.2.1.2 hh.2.2))
    have h0 := (H.seam hp).mpr hy
    rw [exposed_seam hp h0] at hn
    push Not at hn
    exact ⟨i,.inr rfl,⟨lt_of_le_of_ne hp.1.1 (Ne.symm hn.2.2.1),
      lt_of_le_of_ne hp.1.2 hn.2.2.2⟩,hy⟩

end Ports
end
end SaddleShell
