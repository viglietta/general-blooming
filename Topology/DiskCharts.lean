import DiskBase

noncomputable section
namespace SurfaceExact.Disk

def coord (s : DiskI) : ℝ := 2*s.val-1
def horizontal (p : Square) : ℝ := p.2.val * coord p.1
def point (p : Square) : ℝ × ℝ := (horizontal p,p.2.val)
def base (p : Square) : ℝ × ℝ := (horizontal p,(1-p.2.val)/2 + |horizontal p|)
def roof (p : Square) : ℝ × ℝ := (horizontal p,(1+p.2.val)/2)
def atlas : Patches → ℝ × ℝ := Sum.elim base roof
def region : Set (ℝ × ℝ) := {z | |z.1| ≤ z.2 ∧ z.2 ≤ 1}

private theorem coord_bound (s : DiskI) : |coord s| ≤ 1 := by
  unfold coord
  exact abs_le.mpr ⟨by linarith [s.property.1],by linarith [s.property.2]⟩

private theorem coord_ends (s : DiskI) : |coord s| = 1 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    rcases le_total 0 (coord s) with he|he
    · rw [abs_of_nonneg he] at h
      unfold coord at h
      exact Or.inr (Subtype.ext (show s.val = 1 by linarith))
    · rw [abs_of_nonpos he] at h
      unfold coord at h
      exact Or.inl (Subtype.ext (show s.val = 0 by linarith))
  · rintro (rfl|rfl) <;> norm_num [coord]

private theorem horizontal_bound (p : Square) : |horizontal p| ≤ p.2.val := by
  rw [horizontal,abs_mul,abs_of_nonneg p.2.property.1]
  exact mul_le_of_le_one_right p.2.property.1 (coord_bound _)

theorem horizontal_end (p : Square) :
    |horizontal p| = p.2.val ↔ p.2 = 0 ∨ p.1 = 0 ∨ p.1 = 1 := by
  rw [horizontal,abs_mul,abs_of_nonneg p.2.property.1,← coord_ends]
  constructor
  · intro e
    rcases eq_or_ne p.2.val 0 with h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (mul_left_cancel₀ h (e.trans (mul_one _).symm))
  · rintro (h|h)
    · rw [h]; simp
    · rw [h,mul_one]

theorem point_kernel (p q : Square) :
    point p = point q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ p.1 = q.1) := by
  change (horizontal p,p.2.val) = (horizontal q,q.2.val) ↔ _
  rw [Prod.mk.injEq]
  unfold horizontal
  constructor
  · rintro ⟨h,e⟩
    refine ⟨Subtype.ext e,?_⟩
    rcases eq_or_ne p.2.val 0 with z|z
    · exact .inl (Subtype.ext z)
    rw [← e] at h
    have a := mul_left_cancel₀ z h
    unfold coord at a
    exact .inr (Subtype.ext (by linarith))
  · rintro ⟨h,e⟩
    rw [← h]
    rcases e with u|u <;> simp [u]

theorem base_kernel (p q : Square) : base p = base q ↔ point p = point q := by
  simp only [base,point,Prod.mk.injEq]
  constructor
  · rintro ⟨e,h⟩
    rw [e] at h
    exact ⟨e,by linarith⟩
  · rintro ⟨e,h⟩
    rw [e,h]; simp

theorem roof_kernel (p q : Square) : roof p = roof q ↔ point p = point q := by
  simp only [roof,point,Prod.mk.injEq]
  constructor <;> rintro ⟨e,h⟩ <;> exact ⟨e,by linarith⟩

theorem shared (p q : Square) : base p = roof q ↔
    p.2 = q.2 ∧ (p.2 = 0 ∨ (p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1))) := by
  simp only [base,roof,Prod.mk.injEq]
  constructor
  · rintro ⟨e,h⟩
    have hp := horizontal_bound p
    have hq := horizontal_bound q
    rw [← e] at hq
    have he : p.2.val = q.2.val := by linarith
    have h1 := (point_kernel p q).mp (Prod.ext e he)
    refine ⟨h1.1,?_⟩
    have h2 := (horizontal_end p).mp (by linarith)
    exact or_and_left.mpr ⟨h1.2,h2⟩
  · rintro ⟨h,eq⟩
    have he := or_and_left.mp eq
    have key := (point_kernel p q).mpr ⟨h,he.1⟩
    have a : |horizontal p| = p.2.val := (horizontal_end p).mpr he.2
    refine ⟨congrArg Prod.fst key,?_⟩
    rw [a,h]
    ring

theorem point_cont : Continuous point := by
  unfold point horizontal coord
  fun_prop

theorem atlas_cont : Continuous atlas := by
  apply continuous_sum_dom.mpr
  change Continuous base ∧ Continuous roof
  unfold base roof horizontal coord
  constructor <;> fun_prop

theorem point_in (p : Square) : point p ∈ region := ⟨horizontal_bound p,p.2.property.2⟩

theorem point_surj {z : ℝ × ℝ} (hz : z ∈ region) : ∃ p, point p = z := by
  obtain ⟨x,t⟩ := z
  change |x| ≤ t ∧ t ≤ 1 at hz
  have ht := (abs_nonneg x).trans hz.1
  obtain ⟨lo,hi⟩ := abs_le.mp hz.1
  rcases ht.eq_or_lt with h|h
  · subst t
    have hx : x = 0 := by linarith
    exact ⟨(0,0),by simp [point,horizontal,hx]⟩
  have h0 : 0 ≤ (x+t)/(2*t) := div_nonneg (by linarith) (by linarith)
  have h1 : (x+t)/(2*t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨(⟨_,h0,h1⟩,⟨t,ht,hz.2⟩),Prod.ext ?_ rfl⟩
  change t * (2*((x+t)/(2*t))-1) = x
  field_simp
  ring

theorem atlas_in (a : Patches) : atlas a ∈ region := by
  rcases a with p|p
  · change |horizontal p| ≤ (1-p.2.val)/2+|horizontal p| ∧
      (1-p.2.val)/2+|horizontal p| ≤ 1
    constructor <;> linarith [horizontal_bound p,p.2.property.2]
  · change |horizontal p| ≤ (1+p.2.val)/2 ∧ (1+p.2.val)/2 ≤ 1
    constructor <;> linarith [horizontal_bound p,p.2.property.2]

theorem atlas_surj {z : ℝ × ℝ} (hz : z ∈ region) : ∃ a, atlas a = z := by
  obtain ⟨x,t⟩ := z
  change |x| ≤ t ∧ t ≤ 1 at hz
  rcases le_total (2*t) (1+|x|) with h|h
  · have hr : (x,1+2*|x|-2*t) ∈ region :=
      ⟨show |x| ≤ 1+2*|x|-2*t by linarith,show 1+2*|x|-2*t ≤ 1 by linarith [hz.1]⟩
    obtain ⟨p,hp⟩ := point_surj hr
    simp only [point,Prod.mk.injEq] at hp
    refine ⟨.inl p,?_⟩
    change base p = _
    rw [base,hp.1,hp.2]
    congr 1
    ring
  · have hr : (x,2*t-1) ∈ region :=
      ⟨show |x| ≤ 2*t-1 by linarith,show 2*t-1 ≤ 1 by linarith [hz.2]⟩
    obtain ⟨p,hp⟩ := point_surj hr
    simp only [point,Prod.mk.injEq] at hp
    refine ⟨.inr p,?_⟩
    change roof p = _
    rw [roof,hp.1,hp.2]
    congr 1
    ring

theorem seam_hit {p : Square} (h : p.2 = 0 ∨ p.1 = 0 ∨ p.1 = 1) :
    ∃ s, point p = base (s,1) := by
  have hx := (horizontal_bound p).trans p.2.property.2
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  let s : DiskI := ⟨(horizontal p+1)/2,by constructor <;> linarith⟩
  have he : horizontal (s,1) = horizontal p := by
    change 1 * (2*((horizontal p+1)/2)-1) = horizontal p
    ring
  refine ⟨s,?_⟩
  rw [point,base,he,(horizontal_end p).mpr h]
  simp

theorem seam_only {p : Square} {s : DiskI} (h : point p = base (s,1)) :
    p.2 = 0 ∨ p.1 = 0 ∨ p.1 = 1 := by
  simp only [point,base,Prod.mk.injEq,Set.Icc.coe_one,sub_self,zero_div,zero_add] at h
  exact (horizontal_end p).mp (by rw [h.1,h.2])

end SurfaceExact.Disk
