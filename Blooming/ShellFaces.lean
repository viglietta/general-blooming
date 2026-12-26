import ShellSides

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {P Q : Point} {m : Option ι}

namespace Family
variable (F : Family H μ)

def joinedSide : ∀ m, Fin ((F.panel m).n+1) → Prop
  | none,j => ∃ i, F.root i = j
  | some i,j => F.blade i = j

def outside (m : Option ι) : Set Point :=
  {Z | Z ∈ cell (F.panel m).K ∧
    (Z.2.2 = 0 ∨ Z.2.2 = 1 ∨ ∃ j, ¬ F.joinedSide m j ∧
      ((F.panel m).K j).slack Z.1 Z.2.1 Z.2.2 = 0)}

def skin := ⋃ m, (F.panel m).physical '' F.outside m

theorem seam_label {j : Fin ((F.panel m).n+1)} (h : F.joinedSide m j) :
    ∃ i, ∀ u p, (F.panel m).outline.edge j u p = H.attach i u p := by
  cases m with
  | none =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,F.rootRef i⟩
  | some i =>
    change F.blade i = j at h
    subst j
    exact ⟨i,F.leafRef i⟩

theorem seam_location {j : Fin ((F.panel m).n+1)} (h : F.joinedSide m j)
    {u p : ℝ} (hu : u ∈ UnitRange) (he : P = (F.panel m).outline.edge j u p) :
    ∃ i, P.1 ∈ Icc (H.a i) (H.b i) ∧ P.2.1 = 1 ∧
      ∀ v q, (F.panel m).outline.edge j v q = H.attach i v q := by
  obtain ⟨i,hi⟩ := F.seam_label h
  rw [hi] at he
  subst P
  refine ⟨i,?_,rfl,hi⟩
  change (1-u)*H.a i+u*H.b i ∈ Icc (H.a i) (H.b i)
  constructor <;> nlinarith [hu.1,hu.2,H.length i]

theorem single_join {j k : Fin ((F.panel m).n+1)}
    (hj : F.joinedSide m j) (hk : F.joinedSide m k)
    (hp : P ∈ H.block m)
    (h1 : ((F.panel m).K j).slack ((F.panel m).localMap P).1
      ((F.panel m).localMap P).2.1 ((F.panel m).localMap P).2.2 = 0)
    (h2 : ((F.panel m).K k).slack ((F.panel m).localMap P).1
      ((F.panel m).localMap P).2.1 ((F.panel m).localMap P).2.2 = 0) : j = k := by
  obtain ⟨u,hu,he⟩ := (F.panel m).edge_inverse j hp h1
  obtain ⟨v,hv,hf⟩ := (F.panel m).edge_inverse k hp h2
  obtain ⟨a,ha,_,ea⟩ := F.seam_location hj hu he
  obtain ⟨b,hb,_,eb⟩ := F.seam_location hk hv hf
  obtain rfl := H.unique_port ha hb
  have hh := ((F.panel m).incidence j k (1/2) (1/2) 0
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ ⟨le_rfl,zero_le_one⟩).mp
      ((ea _ _).trans (eb _ _).symm)
  rcases hh with ⟨he,_⟩ | ⟨⟨_,he⟩|⟨_,he⟩,_⟩
  · exact he
  · norm_num at he
  · norm_num at he

variable [Fintype ι]

theorem exposed_outside (hp : P ∈ H.block m) (he : P ∈ H.exterior) :
    (F.panel m).localMap P ∈ F.outside m := by
  let M := F.panel m
  have hz := M.local_depth hp
  refine ⟨M.local_in hp,?_⟩
  by_cases h0 : P.2.2 = 0
  · exact Or.inl (hz.trans h0)
  by_cases h1 : P.2.2 = 1
  · exact Or.inr (Or.inl (hz.trans h1))
  refine Or.inr (Or.inr ?_)
  have hh : P ∈ lateral M.L := by
    by_contra hn
    have ho := slice_open_of_strict (M.domain.subset hp) hn
    rw [← M.domain] at ho
    obtain ⟨hx,hy,ha,hb⟩ := Ports.open_box_interior ho
    rcases he.2 with g|g|g|g|g|g <;> first | contradiction | linarith
  obtain ⟨j,u,hu,hu'⟩ := M.outline.full P hh
  have hp' : P.2.2 ∈ UnitRange := hh.1.1
  have hm : M.localMap P = M.A.edge j u P.2.2 :=
    (congrArg M.localMap hu').symm.trans (M.local_edge j hu hp')
  have hj : (M.K j).slack (M.localMap P).1 (M.localMap P).2.1 (M.localMap P).2.2 = 0 := by
    rw [hm]
    exact (M.A.edge_on M.F j hu hp').2
  by_cases h : F.joinedSide m j
  · obtain ⟨i,hi,hy,hi'⟩ := F.seam_location h hu hu'.symm
    have ht : H.roof P.1 = 1 := by
      rcases he.2 with a|a|a|a|a|a <;>
        first | contradiction | linarith [hi.1,hi.2,H.left i,H.right i]
    have hn := Ports.roof_eq_one.mp ht i
    have huend : u = 0 ∨ u = 1 := by
      have hx : (1-u)*H.a i+u*H.b i = P.1 := congrArg Prod.fst
        ((hi' u P.2.2).symm.trans hu')
      by_contra! hne
      have hpos := lt_of_le_of_ne hu.1 (Ne.symm hne.1)
      have hlt := lt_of_le_of_ne hu.2 hne.2
      exact hn ⟨by nlinarith [H.length i],by nlinarith [H.length i]⟩
    have hex : ∃ k, j ≠ k ∧ M.A.endpoint j k u := by
      rcases huend with h'|h'
      · exact ⟨_,(M.A.l j).different,.inl ⟨rfl,h'⟩⟩
      · exact ⟨_,(M.A.r j).different,.inr ⟨rfl,h'⟩⟩
    obtain ⟨k,hjk,hk⟩ := hex
    have hk' : (M.K k).slack (M.localMap P).1 (M.localMap P).2.1 (M.localMap P).2.2 = 0 := by
      rw [hm]
      exact (M.A.edge_endpoint M.F hk hp').2
    exact ⟨k,fun hj' => hjk (F.single_join h hj' hp hj hk'),hk'⟩
  · exact ⟨j,h,hj⟩

theorem outside_exposed (hp : P ∈ H.block m) (ho : (F.panel m).localMap P ∈ F.outside m) :
    P ∈ H.exterior := by
  let M := F.panel m
  have hz := M.local_depth hp
  have hb : P ∈ H.body := by rw [H.cover]; exact mem_iUnion.mpr ⟨m,hp⟩
  rcases ho.2 with h|h|⟨j,hj,he⟩
  · exact ⟨hb,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hz.symm.trans h)))))⟩
  · exact ⟨hb,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz.symm.trans h)))))⟩
  by_contra hn
  obtain ⟨u,hu,hu'⟩ := M.edge_inverse j hp he
  have hp' : P.2.2 ∈ UnitRange := (M.domain.subset hp).1
  have hl : P ∈ lateral M.L := hu'.symm ▸ M.outline.on j u P.2.2 hu hp'
  have hs : ¬ SliceOpen (H.block m) P := by
    intro h
    exact slice_open_not_lateral (M.domain ▸ h : SliceOpen (cell M.L) P) hl
  obtain ⟨i,hi,hx,hy⟩ := Ports.hidden_lateral hp hn hs
  have hg : ∃ k, F.joinedSide m k ∧ ∀ v q, M.outline.edge k v q = H.attach i v q := by
    rcases hi with rfl|rfl
    · exact ⟨F.root i,⟨i,rfl⟩,F.rootRef i⟩
    · exact ⟨F.blade i,rfl,F.leafRef i⟩
  obtain ⟨k,hk,he'⟩ := hg
  have hleaf : P ∈ H.block (some i) :=
    ⟨⟨hx.1.le,hx.2.le⟩,⟨hy.ge,hy.le.trans (le_add_of_nonneg_right (H.tent_nonneg i _))⟩,hp'⟩
  obtain ⟨v,hv,eqv⟩ := H.on_attach hleaf hy
  have heq : M.outline.edge j u P.2.2 = M.outline.edge k v P.2.2 :=
    hu'.symm.trans (eqv.trans (he' _ _).symm)
  have hh := (M.incidence j k u v P.2.2 hu hv hp').mp heq
  rcases hh with ⟨rfl,_⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · contradiction
  · have hl' : P.1 = H.a i := by simpa [Ports.attach] using congrArg Prod.fst eqv
    exact hx.1.ne' hl'
  · have hr' : P.1 = H.b i := by simpa [Ports.attach] using congrArg Prod.fst eqv
    exact hx.2.ne hr'

theorem charts_skin : F.charts.surface = F.skin := by
  unfold StarCharts.surface skin
  apply iUnion_congr
  intro m
  ext R
  constructor
  · rintro ⟨P,⟨hp,he⟩,rfl⟩
    exact ⟨_,F.exposed_outside hp he,rfl⟩
  · rintro ⟨Z,hz,rfl⟩
    have h : Z ∈ (F.panel m).localMap '' H.block m := by
      rw [(F.panel m).local_image]
      exact hz.1
    obtain ⟨P,hp,rfl⟩ := h
    exact ⟨P,⟨hp,F.outside_exposed hp hz⟩,rfl⟩

theorem geometric_ball :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ F.solid,
    ∃ s : Metric.sphere center3 (1/2) ≃ₜ F.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  ⟨F.charts.ballHomeo.trans (Homeomorph.setCongr F.charts_solid),
   F.charts.sphereHomeo.trans (Homeomorph.setCongr F.charts_skin),fun _ => rfl⟩

end Family
end
end SaddleShell
