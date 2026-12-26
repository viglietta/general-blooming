import DiskCharts

noncomputable section
namespace SurfaceExact.Disk

variable {X : Type} [TopologicalSpace X] {B D : Set X} {J K : DiskI → X}

structure Half (D : Set X) (J K : DiskI → X) (h : Square → X) : Prop where
  cont : Continuous h
  image : Set.range h = D
  top : ∀ s, h (s,1) = K s
  kernel : ∀ p q, h p = h q ↔ point p = point q
  seam : ∀ p s, h p = J s ↔ point p = base (s,1)

def charts (r : DiskRim B J K) : Patches → B × DiskI :=
  Sum.elim (fun p => (⟨J p.1,r.left p.1⟩,p.2)) (fun p => (⟨K p.1,r.right p.1⟩,p.2))

theorem charts_cont (r : DiskRim B J K) : Continuous (charts r) := by
  apply continuous_sum_dom.mpr
  exact ⟨((r.contJ.comp continuous_fst).subtype_mk _).prodMk continuous_snd,
    ((r.contK.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩

theorem charts_surj (r : DiskRim B J K) : Function.Surjective (charts r) := by
  rintro ⟨⟨x,hx⟩,t⟩
  rw [r.cover] at hx
  rcases hx with ⟨s,rfl⟩|⟨s,rfl⟩
  · exact ⟨.inl (s,t),rfl⟩
  · exact ⟨.inr (s,t),rfl⟩

private theorem atlas_kernel (r : DiskRim B J K) {f : B × DiskI → X}
    (he : ∀ x y, f x = f y ↔ x.2 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1))
    (p q : Patches) : atlas p = atlas q ↔ f (charts r p) = f (charts r q) := by
  have cross (a b : Square) :
      base a = roof b ↔ f (charts r (.inl a)) = f (charts r (.inr b)) := by
    rw [shared,he]
    simp only [charts,Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,r.meet]
  rcases p with a|a <;> rcases q with b|b
  · change base a = base b ↔ _
    rw [base_kernel,point_kernel,he]
    simp only [charts,Sum.elim_inl,Subtype.mk.injEq,r.injJ.eq_iff]
  · exact cross _ _
  · exact eq_comm.trans ((cross b a).trans eq_comm)
  · change roof a = roof b ↔ _
    rw [roof_kernel,point_kernel,he]
    simp only [charts,Sum.elim_inr,Subtype.mk.injEq,r.injK.eq_iff]

theorem recenter (h : IsCone D B) (r : DiskRim B J K) :
    ∃ g, Half D J K g := by
  obtain ⟨f,cf,rf,top,kern⟩ := h
  let u : Patches → region := fun p => ⟨atlas p,atlas_in p⟩
  have cu : Continuous u := atlas_cont.subtype_mk _
  have su : Function.Surjective u := by
    intro x
    obtain ⟨p,hp⟩ := atlas_surj x.property
    exact ⟨p,Subtype.ext hp⟩
  have ker (p q : Patches) : u p = u q ↔ f (charts r p) = f (charts r q) :=
    Subtype.ext_iff.trans (atlas_kernel r kern p q)
  obtain ⟨g,cg,eg⟩ := descend cu (cf.comp (charts_cont r)) su
    (fun p q eq => (ker p q).mp eq)
  have inj : Function.Injective g := by
    intro x y hx
    obtain ⟨p,rfl⟩ := su x
    obtain ⟨q,rfl⟩ := su y
    rw [eg,eg] at hx
    exact (ker p q).mpr hx
  let v : Square → region := fun p => ⟨point p,point_in p⟩
  have cv : Continuous v := point_cont.subtype_mk _
  have sv : Function.Surjective v := by
    intro x
    obtain ⟨p,hp⟩ := point_surj x.property
    exact ⟨p,Subtype.ext hp⟩
  have rim (s : DiskI) : g (u (.inl (s,1))) = J s :=
    (eg _).trans (top ⟨J s,r.left s⟩)
  refine ⟨g ∘ v, cg.comp cv, ?_, ?_, ?_, ?_⟩
  · rw [Function.Surjective.range_comp sv]
    rw [← Function.Surjective.range_comp su g,show g ∘ u = f ∘ charts r from funext eg,
      Function.Surjective.range_comp (charts_surj r),rf]
  · intro s
    have eq : v (s,1) = u (.inr (s,1)) := by
      apply Subtype.ext
      change point (s,1) = roof (s,1)
      norm_num [point,roof]
    exact (congrArg g eq).trans ((eg _).trans (top ⟨K s,r.right s⟩))
  · intro p q
    exact inj.eq_iff.trans Subtype.ext_iff
  · intro p s
    rw [← rim s]
    exact inj.eq_iff.trans Subtype.ext_iff

end SurfaceExact.Disk
