import ShellRim

namespace SaddleShell
noncomputable section
open Set

namespace Panel
variable {ι : Type*} {L : ι → Side} {μ x y : ℝ} {i : ι} (F : Panel L μ)

include F in
theorem no_tangent (h : ∀ i, (L i).a*x+(L i).b*y ≤ 0)
    (hi : (L i).a*x+(L i).b*y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨j,k,hjk,⟨A⟩,⟨B⟩⟩ := F.ends i
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have hb := (F.transported B h0).1
  have hc := (F.transported B h0).2.2 j A.different hjk.symm
  have he := (F.transported A h0).2.1
  have hs : OnSide L i (B.X 0+x) (B.Y 0+y) 0 := by
    refine ⟨⟨h0,fun l => ?_⟩,?_⟩
    · have hh : 0 ≤ (L l).slack (B.X 0) (B.Y 0) 0 := hb.1.2 l
      change 0 ≤ (L l).slack (B.X 0+x) (B.Y 0+y) 0
      unfold Side.slack at hh ⊢
      linarith [h l]
    · have hh := hb.2
      unfold Side.slack at hh ⊢
      linarith
  obtain ⟨u,hu,hx,hy⟩ := (F.edge_exact A B hjk h0).mp hs
  have hn := mul_le_of_le_one_left (show 0 ≤ (L j).slack (B.X 0) (B.Y 0) 0
    by linarith [F.small.1]) hu.2
  have hij : (L j).a*x+(L j).b*y = 0 := by
    have h1 := congrArg (fun z => (L j).a*z) hx
    have h2 := congrArg (fun z => (L j).b*z) hy
    have h3 := congrArg (fun z => (1-u)*z) he
    unfold Side.slack at hn h3
    linarith [h j]
  exact Side.unique (abs_pos.mp (F.small.1.trans_le A.angle))
    (x := x) (y := y) (z := 0) (w := 0) (p := 0)
    (by unfold Side.slack; linarith) (by unfold Side.slack; linarith)

include F in
theorem no_escape [Fintype ι] [Nonempty ι]
    (h : ∀ i, (L i).a*x+(L i).b*y ≤ 0) : x = 0 ∧ y = 0 := by
  by_cases hh : ∃ i, (L i).a*x+(L i).b*y = 0
  · obtain ⟨i,hi⟩ := hh
    exact F.no_tangent h hi
  push Not at hh
  have hn : ∀ i, 0 < -((L i).a*x+(L i).b*y) :=
    fun i => neg_pos.mpr (lt_of_le_of_ne (h i) (hh i))
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j,k,_,⟨A⟩,_⟩ := F.ends i
  have hd := abs_pos.mp (F.small.1.trans_le A.angle)
  have ht : ∃ u v, (L i).a*u+(L i).b*v = 0 ∧ 0 < (L j).a*u+(L j).b*v := by
    unfold Side.det at hd
    rcases lt_or_gt_of_ne hd with hl|hl
    · exact ⟨(L i).b,-(L i).a,by ring,by linarith⟩
    · exact ⟨-(L i).b,(L i).a,by ring,by linarith⟩
  obtain ⟨u,v,hi,hj⟩ := ht
  let f := fun l => ((L l).a*u+(L l).b*v) / -((L l).a*x+(L l).b*y)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ f (Finset.univ_nonempty_iff.mpr ⟨i⟩)
  have hf := (show 0 < f j from div_pos hj (hn j)).trans_le (hm j (Finset.mem_univ _))
  have h1 : ∀ l, (L l).a*(f m*x+u)+(L l).b*(f m*y+v) ≤ 0 := by
    intro l
    have h2 := (div_le_iff₀ (hn l)).mp (hm l (Finset.mem_univ _))
    linarith
  have h2 : (L m).a*(f m*x+u)+(L m).b*(f m*y+v) = 0 := by
    have h3 : f m * -((L m).a*x+(L m).b*y) = (L m).a*u+(L m).b*v :=
      div_mul_cancel₀ _ (hn m).ne'
    linarith
  obtain ⟨hx,hy⟩ := F.no_tangent h1 h2
  have h3 := h1 i
  have h4 := mul_pos hf (hn i)
  exfalso
  linarith [congrArg (fun z => (L i).a*z) hx,congrArg (fun z => (L i).b*z) hy]

def fan [Fintype ι] [Nonempty ι] (A : Corners L μ) (i : ι) : Frame L :=
  A.frame F i (fun _ _ => F.no_escape)

end Panel
end
end SaddleShell
