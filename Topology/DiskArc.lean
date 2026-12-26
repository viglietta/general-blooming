import DiskSegments

noncomputable section
namespace SurfaceExact.DiskArc

private def left (t : DiskI) : DiskI :=
  ⟨t.val / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private def right (t : DiskI) : DiskI :=
  ⟨(t.val + 1) / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private def halves : DiskI ⊕ DiskI → DiskI := Sum.elim left right

private theorem halves_cont : Continuous halves := by
  apply continuous_sum_dom.mpr
  change Continuous left ∧ Continuous right
  unfold left right
  constructor <;> fun_prop

private theorem halves_onto : Function.Surjective halves := by
  intro t
  rcases le_total (2*t.val) 1 with h|h
  · let x : DiskI := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    exact ⟨.inl x,Subtype.ext (show (2*t.val)/2 = t.val by ring)⟩
  · let x : DiskI := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    exact ⟨.inr x,Subtype.ext (show (2*t.val-1+1)/2 = t.val by ring)⟩

variable {X : Type} [TopologicalSpace X] {U V : Set X} {x y z : X}

omit [TopologicalSpace X] in
private theorem halves_ker {f g : DiskI → X} (a : Function.Injective f)
    (b : Function.Injective g) (cross : ∀ s t, f s = g t ↔ s = 1 ∧ t = 0)
    (p q : DiskI ⊕ DiskI) : halves p = halves q ↔ Sum.elim f g p = Sum.elim f g q := by
  have key (s t : DiskI) : left s = right t ↔ f s = g t := by
    rw [cross]
    constructor
    · intro e
      have h : s.val / 2 = (t.val + 1) / 2 := congrArg Subtype.val e
      exact ⟨Subtype.ext (show s.val = 1 by linarith [s.property.2,t.property.1]),
        Subtype.ext (show t.val = 0 by linarith [s.property.2,t.property.1])⟩
    · rintro ⟨rfl,rfl⟩
      exact Subtype.ext (show (1 : ℝ)/2 = (0+1)/2 by ring)
  rcases p with s|s <;> rcases q with t|t
  · change left s = left t ↔ f s = f t
    rw [a.eq_iff]
    constructor
    · intro e
      have h : s.val / 2 = t.val / 2 := congrArg Subtype.val e
      exact Subtype.ext (by linarith)
    · exact congrArg left
  · exact key s t
  · exact eq_comm.trans ((key t s).trans eq_comm)
  · change right s = right t ↔ g s = g t
    rw [b.eq_iff]
    constructor
    · intro e
      have h : (s.val + 1) / 2 = (t.val + 1) / 2 := congrArg Subtype.val e
      exact Subtype.ext (by linarith)
    · exact congrArg right

theorem reverse (a : DiskArc U x y) : DiskArc U y x := by
  obtain ⟨f,c,i,s,t,r⟩ := a
  refine ⟨f ∘ unitInterval.symm,c.comp unitInterval.continuous_symm,
    i.comp unitInterval.symm_bijective.1,?_,?_,?_⟩
  · exact (congrArg f unitInterval.symm_zero).trans t
  · exact (congrArg f unitInterval.symm_one).trans s
  · exact (unitInterval.symm_bijective.2.range_comp f).trans r

theorem join (a : DiskArc U x y) (b : DiskArc V y z)
    (meet : ∀ w, w ∈ U → w ∈ V → w = y) : DiskArc (U ∪ V) x z := by
  obtain ⟨f,cf,if',f0,f1,rf⟩ := a
  obtain ⟨g,cg,ig,g0,g1,rg⟩ := b
  have cross (s t : DiskI) : f s = g t ↔ s = 1 ∧ t = 0 := by
    constructor
    · intro e
      have h : f s = y := meet _ (rf ▸ Set.mem_range_self s)
        (e.symm ▸ (rg ▸ Set.mem_range_self t))
      exact ⟨if' (h.trans f1.symm),ig (e.symm.trans (h.trans g0.symm))⟩
    · rintro ⟨rfl,rfl⟩
      exact f1.trans g0.symm
  have kern := halves_ker if' ig cross
  have c : Continuous (Sum.elim f g) := continuous_sum_dom.mpr ⟨cf,cg⟩
  obtain ⟨h,ch,e⟩ := Disk.descend halves_cont c halves_onto (fun p q t => (kern p q).mp t)
  refine ⟨h,ch,?_,?_,?_,?_⟩
  · intro s t e'
    obtain ⟨p,rfl⟩ := halves_onto s
    obtain ⟨q,rfl⟩ := halves_onto t
    rw [e,e] at e'
    exact (kern _ _).mpr e'
  · have hz : halves (.inl 0) = 0 := Subtype.ext (show (0:ℝ)/2 = 0 by ring)
    exact (congrArg h hz).symm.trans ((e _).trans f0)
  · have hz : halves (.inr 1) = 1 := Subtype.ext (show ((1:ℝ)+1)/2 = 1 by ring)
    exact (congrArg h hz).symm.trans ((e _).trans g1)
  · rw [← halves_onto.range_comp h,show h ∘ halves = Sum.elim f g from funext e,← rf,← rg]
    ext w
    constructor
    · rintro ⟨s|t,rfl⟩
      · exact Or.inl ⟨s,rfl⟩
      · exact Or.inr ⟨t,rfl⟩
    · rintro (⟨s,rfl⟩|⟨t,rfl⟩)
      · exact ⟨.inl s,rfl⟩
      · exact ⟨.inr t,rfl⟩

theorem rim_fixed {J : DiskI → X} (cJ : Continuous J) (iJ : Function.Injective J)
    (b : DiskArc V (J 0) (J 1))
    (meet : ∀ w, w ∈ Set.range J → w ∈ V → w = J 0 ∨ w = J 1) :
    ∃ K, DiskRim (Set.range J ∪ V) J K := by
  obtain ⟨g,cg,ig,g0,g1,rg⟩ := b
  refine ⟨g,cJ,cg,iJ,ig,by rw [rg],?_⟩
  intro s t
  constructor
  · intro e
    rcases meet _ (Set.mem_range_self s) (e.symm ▸ (rg ▸ Set.mem_range_self t)) with h|h
    · rw [iJ h,ig (e.symm.trans (h.trans g0.symm))]
      simp
    · rw [iJ h,ig (e.symm.trans (h.trans g1.symm))]
      simp
  · rintro ⟨rfl,h⟩
    rcases h with rfl|rfl
    · exact g0.symm
    · exact g1.symm

theorem rim (a : DiskArc U x y) (b : DiskArc V x y)
    (meet : ∀ w, w ∈ U → w ∈ V → w = x ∨ w = y) :
    ∃ J K, DiskRim (U ∪ V) J K := by
  obtain ⟨f,cf,if',rfl,rfl,rfl⟩ := a
  exact ⟨f,rim_fixed cf if' b meet⟩

end SurfaceExact.DiskArc
