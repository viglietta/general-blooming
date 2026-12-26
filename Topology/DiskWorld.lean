import DiskLatitude

noncomputable section
namespace SurfaceExact.Disk

variable {X : Type} [TopologicalSpace X] {B : Set X} {J K : DiskI → X}

abbrev World := Patches ⊕ Patches

def upper (p : Patches) : Space := ((lane p).1,(lane p).2,1 - latitude p)
def lower (p : Patches) : Space := ((lane p).1,(lane p).2,latitude p - 1)
def world : World → Space := Sum.elim upper lower

theorem world_cont : Continuous world := by
  apply continuous_sum_dom.mpr
  exact ⟨lane_cont.fst.prodMk (lane_cont.snd.prodMk (continuous_const.sub lat_cont)),
    lane_cont.fst.prodMk (lane_cont.snd.prodMk (lat_cont.sub continuous_const))⟩

private theorem lat_le (p : Patches) : latitude p ≤ 1 := by
  rcases p with x|x
  · change |horizontal x| + abs (x.2.val - |horizontal x|) ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (show |horizontal x| ≤ x.2.val from (point_in x).1))]
    linarith [x.2.property.2]
  · change |horizontal x| + abs (|horizontal x| - x.2.val) ≤ 1
    rw [abs_of_nonpos (sub_nonpos.mpr (show |horizontal x| ≤ x.2.val from (point_in x).1))]
    linarith [x.2.property.2]

theorem world_in (p : World) : world p ∈ octa := by
  rcases p with x|x
  · change latitude x + |1 - latitude x| = 1
    rw [abs_of_nonneg (sub_nonneg.mpr (lat_le x))]
    ring
  · change latitude x + |latitude x - 1| = 1
    rw [abs_of_nonpos (sub_nonpos.mpr (lat_le x))]
    ring

theorem world_onto {p : Space} (h : p ∈ octa) : ∃ q, world q = p := by
  obtain ⟨x,y,z⟩ := p
  change |x| + |y| + |z| = 1 at h
  obtain ⟨q,hq⟩ := lane_onto (show |x| + |y| ≤ 1 by linarith [abs_nonneg z])
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz] at h
    refine ⟨.inl q,?_⟩
    change upper q = _
    simp only [upper,latitude,hq,Prod.mk.injEq]
    exact ⟨trivial,trivial,by linarith⟩
  · rw [abs_of_nonpos hz] at h
    refine ⟨.inr q,?_⟩
    change lower q = _
    simp only [lower,latitude,hq,Prod.mk.injEq]
    exact ⟨trivial,trivial,by linarith⟩

private theorem up_ker (p q : Patches) : upper p = upper q ↔ lane p = lane q := by
  constructor
  · intro h
    exact Prod.ext (congrArg (fun t : Space => t.1) h) (congrArg (fun t => t.2.1) h)
  · intro h
    simp only [upper,latitude,h]

private theorem low_ker (p q : Patches) : lower p = lower q ↔ lane p = lane q := by
  constructor
  · intro h
    exact Prod.ext (congrArg (fun t : Space => t.1) h) (congrArg (fun t => t.2.1) h)
  · intro h
    simp only [lower,latitude,h]

private theorem pole_ker (p q : Patches) :
    upper p = lower q ↔ lane p = lane q ∧ latitude p = 1 := by
  constructor
  · intro h
    have e : lane p = lane q :=
      Prod.ext (congrArg (fun t : Space => t.1) h) (congrArg (fun t => t.2.1) h)
    have he : 1 - latitude p = latitude q - 1 := congrArg (fun t => t.2.2) h
    rw [show latitude q = latitude p by simp only [latitude,e]] at he
    exact ⟨e,by linarith⟩
  · rintro ⟨e,h⟩
    have g : latitude q = 1 := by simpa only [latitude,e] using h
    simp only [upper,lower,e,h,g,sub_self]

def both (r : DiskRim B J K) (f g : B × DiskI → X) : World → X :=
  Sum.elim (f ∘ charts r) (g ∘ charts r)

theorem world_ker (r : DiskRim B J K) {f g : B × DiskI → X}
    (kf : ∀ x y, f x = f y ↔ x.2 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1))
    (kg : ∀ x y, g x = g y ↔ x.2 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1))
    (tf : ∀ x : B, f (x,1) = x.val) (tg : ∀ x : B, g (x,1) = x.val)
    (meet : Set.range f ∩ Set.range g = B)
    (p q : World) : world p = world q ↔ both r f g p = both r f g q := by
  have cross (x y : Patches) : upper x = lower y ↔ f (charts r x) = g (charts r y) := by
    rw [pole_ker,lane_ker r,lat_cl r]
    generalize charts r x = a
    generalize charts r y = b
    obtain ⟨x,i⟩ := a
    obtain ⟨y,j⟩ := b
    simp only
    constructor
    · rintro ⟨⟨rfl,eq⟩,hi⟩
      have e : i = 1 := Subtype.ext hi
      rw [e] at eq ⊢
      have exy := eq.resolve_left one_ne_zero
      rw [exy,tf,tg]
    · intro he
      have hx : f (x,i) ∈ B := by
        apply (Set.ext_iff.mp meet _).mp
        exact ⟨⟨_,rfl⟩,⟨_,he.symm⟩⟩
      let z : B := ⟨f (x,i),hx⟩
      have hi : i = 1 := ((kf _ (z,1)).mp (tf z).symm).1
      have hj : j = 1 := ((kg _ (z,1)).mp (he.symm.trans (tg z).symm)).1
      rw [hi,hj,tf,tg] at he
      rw [hi,hj]
      exact ⟨⟨rfl,Or.inr (Subtype.ext he)⟩,rfl⟩
  rcases p with x|x <;> rcases q with y|y
  · simp only [world,both,Sum.elim_inl,Function.comp_apply,up_ker,lane_ker r,kf]
  · exact cross x y
  · exact eq_comm.trans ((cross y x).trans eq_comm)
  · simp only [world,both,Sum.elim_inr,Function.comp_apply,low_ker,lane_ker r,kg]

end SurfaceExact.Disk
