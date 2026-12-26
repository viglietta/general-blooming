import DiskOcta

noncomputable section
namespace SurfaceExact.Disk

variable {X : Type} [TopologicalSpace X] {B : Set X} {J K : DiskI → X}

def north (p : Square) : ℝ × ℝ := (horizontal p,p.2.val - |horizontal p|)
def south (p : Square) : ℝ × ℝ := (horizontal p,|horizontal p| - p.2.val)
def lane : Patches → ℝ × ℝ := Sum.elim north south
def latitude (p : Patches) : ℝ := |(lane p).1| + |(lane p).2|

theorem lane_cont : Continuous lane := by
  apply continuous_sum_dom.mpr
  change Continuous north ∧ Continuous south
  unfold north south horizontal coord
  constructor <;> fun_prop

theorem lat_cont : Continuous latitude := lane_cont.fst.abs.add lane_cont.snd.abs

theorem lat_cl (r : DiskRim B J K) (p : Patches) :
    latitude p = (charts r p).2.val := by
  rcases p with x|x
  · change |horizontal x| + abs (x.2.val - |horizontal x|) = x.2.val
    rw [abs_of_nonneg (sub_nonneg.mpr (show |horizontal x| ≤ x.2.val from (point_in x).1))]
    ring
  · change |horizontal x| + abs (|horizontal x| - x.2.val) = x.2.val
    rw [abs_of_nonpos (sub_nonpos.mpr (show |horizontal x| ≤ x.2.val from (point_in x).1))]
    ring

private theorem north_ker (p q : Square) : north p = north q ↔ point p = point q := by
  simp only [north,point,Prod.mk.injEq]
  constructor <;> rintro ⟨e,h⟩
  · rw [e] at h
    exact ⟨e,by linarith⟩
  · rw [e,h]
    simp

private theorem south_ker (p q : Square) : south p = south q ↔ point p = point q := by
  simp only [south,point,Prod.mk.injEq]
  constructor <;> rintro ⟨e,h⟩
  · rw [e] at h
    exact ⟨e,by linarith⟩
  · rw [e,h]
    simp

private theorem opposite_ker (p q : Square) : north p = south q ↔ base p = roof q := by
  simp only [north,south,base,roof,Prod.mk.injEq]
  constructor <;> rintro ⟨e,h⟩
  · rw [← e] at h
    exact ⟨e,by linarith⟩
  · rw [← e]
    exact ⟨rfl,by linarith⟩

theorem lane_ker (r : DiskRim B J K) (p q : Patches) :
    lane p = lane q ↔ (charts r p).2 = (charts r q).2 ∧
      ((charts r p).2 = 0 ∨ (charts r p).1 = (charts r q).1) := by
  have cross {U W : DiskI → X} (rr : DiskRim B U W) (a b : Square) :
      north a = south b ↔ (charts rr (.inl a)).2 = (charts rr (.inr b)).2 ∧
        ((charts rr (.inl a)).2 = 0 ∨ (charts rr (.inl a)).1 = (charts rr (.inr b)).1) := by
    rw [opposite_ker,shared]
    simp only [charts,Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,rr.meet]
  rcases p with x|x <;> rcases q with y|y
  · simp only [lane,Sum.elim_inl,north_ker,point_kernel,charts,Subtype.mk.injEq,r.injJ.eq_iff]
  · exact cross r x y
  · have h := cross r y x
    simp only [lane,Sum.elim_inl,Sum.elim_inr,charts,Subtype.mk.injEq] at h ⊢
    rw [eq_comm,h]
    constructor <;> rintro ⟨e,h⟩ <;> exact ⟨e.symm,h.imp (fun z => e.symm.trans z) Eq.symm⟩
  · simp only [lane,Sum.elim_inr,south_ker,point_kernel,charts,Subtype.mk.injEq,r.injK.eq_iff]

theorem lane_onto {x y : ℝ} (h : |x| + |y| ≤ 1) : ∃ p, lane p = (x,y) := by
  obtain ⟨p,hp⟩ := point_surj (z := (x,|x| + |y|)) ⟨le_add_of_nonneg_right (abs_nonneg _),h⟩
  obtain ⟨hx,hr⟩ := Prod.mk.inj hp
  rcases le_total 0 y with hy|hy
  · refine ⟨.inl p,Prod.ext hx ?_⟩
    change p.2.val - |horizontal p| = y
    rw [hx,hr,abs_of_nonneg hy]
    ring
  · refine ⟨.inr p,Prod.ext hx ?_⟩
    change |horizontal p| - p.2.val = y
    rw [hx,hr,abs_of_nonpos hy]
    ring

end SurfaceExact.Disk
