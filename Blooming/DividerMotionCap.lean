import DividerMotionBall

noncomputable section
namespace SaddleShell.DividerMotion
open Set Filter Metric
open scoped Topology

structure Cap where
  h : ℝ → ℝ
  cont : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  pos : ∀ x, 0 < h x ↔ x ∈ Ioo (1/4:ℝ) (3/4)

namespace Cap
variable (C : Cap) {P Q : Point} {x v : ℝ}

def body := {P : Point | P.1 ∈ Icc (1/4:ℝ) (3/4) ∧ P.2.1 ∈ Icc 0 (C.h P.1) ∧
  P.2.2 ∈ UnitRange}
def skin := {P : Point | P ∈ C.body ∧
  (P.2.1 = 0 ∨ P.2.1 = C.h P.1 ∨ P.2.2 = 0 ∨ P.2.2 = 1)}

def slot (P : Point) := 1/2 + (P.1-P.2.1)/4
def step (P : Point) := min P.1 P.2.1
def size (x : ℝ) := min (4*x-1) (3-4*x)
def point (x v z : ℝ) : Point := (v+max (4*x-2) 0,v+max (2-4*x) 0,z)

theorem coordinates (P : Point) : point (slot P) (step P) P.2.2 = P := by
  unfold point slot step
  rcases le_total P.1 P.2.1 with h|h
  · rw [min_eq_left h,max_eq_right (by linarith),max_eq_left (by linarith)]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [min_eq_right h,max_eq_left (by linarith),max_eq_right (by linarith)]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

theorem forward (x v z : ℝ) :
    slot (point x v z) = x ∧ step (point x v z) = v := by
  unfold slot point step
  rcases le_total x (1/2) with h|h
  · rw [max_eq_right (by linarith),max_eq_left (by linarith),min_eq_left (by linarith)]
    constructor <;> ring
  rw [max_eq_left (by linarith),max_eq_right (by linarith),min_eq_right (by linarith)]
  constructor <;> ring

theorem dims (hp : P ∈ box3) :
    slot P ∈ Icc (1/4:ℝ) (3/4) ∧ step P ∈ Icc 0 (size (slot P)) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := hp
  simp only [slot,size,step,mem_Icc,le_min_iff]
  rcases le_total P.1 P.2.1 with h|h
  · rw [min_eq_left h]
    exact ⟨⟨by linarith,by linarith⟩,⟨a,c⟩,by linarith,by linarith⟩
  rw [min_eq_right h]
  exact ⟨⟨by linarith,by linarith⟩,⟨a,c⟩,by linarith,by linarith⟩

theorem point_in {z : ℝ} (hv : v ∈ Icc 0 (size x)) (hz : z ∈ UnitRange) :
    point x v z ∈ box3 := by
  obtain ⟨h,k⟩ := le_min_iff.mp hv.2
  have a := hv.1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hz⟩ <;> simp only [point] <;>
    first | linarith [le_max_right (4*x-2) (0:ℝ),le_max_right (2-4*x) (0:ℝ)]
          | rw [add_comm,← le_sub_iff_add_le,max_le_iff]; constructor <;> linarith

theorem border (hp : P ∈ box3) :
    P ∈ boxSurface ↔ step P = 0 ∨ step P = size (slot P) ∨ P.2.2 = 0 ∨ P.2.2 = 1 := by
  rw [boxSurface,mem_ofPred_eq,and_iff_right hp]
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := hp
  unfold step size slot
  rcases le_total P.1 P.2.1 with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    grind
  rw [min_eq_right h,min_eq_right (by linarith)]
  grind

def factor (x : ℝ) := C.h x / size x
def scale (P : Point) := step P * C.factor (slot P)
def warp (P : Point) : Point := (slot P,C.scale P,P.2.2)

theorem factor_size (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
    0 ≤ size x ∧ size x * C.factor x = C.h x ∧ (0 < size x → 0 < C.factor x) := by
  have hn : 0 ≤ size x := le_min (by linarith [hx.1]) (by linarith [hx.2])
  have h : 0 < C.h x ↔ 0 < size x := by
    rw [C.pos,mem_Ioo,size,lt_min_iff]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rcases hn.eq_or_lt with e|e
  · have z := le_antisymm (not_lt.mp (h.not.mpr (not_lt.mpr e.ge))) (C.nonneg x)
    exact ⟨hn,by rw [← e,zero_mul,z],fun f => (f.ne e).elim⟩
  exact ⟨hn,mul_div_cancel₀ _ e.ne',fun _ => div_pos (h.mpr e) e⟩

theorem cancel (hx : x ∈ Icc (1/4:ℝ) (3/4)) {w : ℝ}
    (hv : v ∈ Icc 0 (size x)) (hw : w ∈ Icc 0 (size x)) :
    v*C.factor x = w*C.factor x ↔ v = w := by
  obtain ⟨hn,_,h⟩ := C.factor_size hx
  rcases hn.eq_or_lt with e|e
  · exact iff_of_true (by rw [show v = w by linarith [hv.1,hv.2,hw.1,hw.2]])
      (by linarith [hv.1,hv.2,hw.1,hw.2])
  exact mul_left_inj' (h e).ne'

theorem limits (hp : P ∈ box3) : C.scale P ∈ Icc 0 (C.h (slot P)) := by
  obtain ⟨hx,hv⟩ := dims hp
  obtain ⟨hn,he,_⟩ := C.factor_size hx
  have hf : 0 ≤ C.factor (slot P) := div_nonneg (C.nonneg _) hn
  exact ⟨mul_nonneg hv.1 hf,(mul_le_mul_of_nonneg_right hv.2 hf).trans he.le⟩

theorem continuous : ContinuousOn C.warp box3 := by
  have hx : Continuous slot := by unfold slot; fun_prop
  have ha : Continuous step := by unfold step; fun_prop
  have hb : Continuous size := by unfold size; fun_prop
  have hc : ContinuousOn C.scale box3 := by
    intro P hp
    by_cases h : size (slot P) = 0
    · have e : C.h (slot P) = 0 := by
        rw [← (C.factor_size (dims hp).1).2.1,h,zero_mul]
      have f : C.scale P = 0 := le_antisymm ((C.limits hp).2.trans e.le) (C.limits hp).1
      unfold ContinuousWithinAt
      rw [f]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
        (h := C.h ∘ slot) tendsto_const_nhds
      · rw [← e]
        exact (C.cont.comp hx).continuousWithinAt
      · exact eventually_mem_nhdsWithin.mono fun _ hq => (C.limits hq).1
      · exact eventually_mem_nhdsWithin.mono fun _ hq => (C.limits hq).2
    exact (ha.continuousAt.mul ((C.cont.comp hx).continuousAt.div
      (hb.comp hx).continuousAt h)).continuousWithinAt
  exact hx.continuousOn.prodMk (hc.prodMk (continuous_snd.snd.continuousOn))

theorem inj : InjOn C.warp box3 := by
  intro P hp Q hq he
  obtain ⟨a,b,c⟩ := (show slot P = slot Q ∧ C.scale P = C.scale Q ∧ P.2.2 = Q.2.2 by
    simpa only [warp,Prod.mk.injEq] using he)
  have h := (dims hq).2
  unfold scale at b
  rw [← a] at h b
  have e := (C.cancel (dims hp).1 (dims hp).2 h).mp b
  exact (coordinates P).symm.trans (by rw [a,e,c,coordinates])

theorem image : C.warp '' box3 = C.body := by
  apply Subset.antisymm
  · rintro _ ⟨P,hp,rfl⟩
    exact ⟨(dims hp).1,C.limits hp,hp.2.2⟩
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
  obtain ⟨hn,he,_⟩ := C.factor_size hx
  have hm : y ∈ Icc (0*C.factor x) (size x*C.factor x) := by rw [zero_mul,he]; exact hy
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc hn
    (show ContinuousOn (fun v => v*C.factor x) (Icc 0 (size x)) from
      (continuous_id.mul continuous_const).continuousOn) hm
  refine ⟨point x v z,point_in hv hz,?_⟩
  simp only [warp,scale,(forward x v z).1,(forward x v z).2,eq]
  rfl

theorem skin_image : C.warp '' boxSurface = C.skin := by
  have h (P : Point) (hp : P ∈ box3) : C.warp P ∈ C.skin ↔ P ∈ boxSurface := by
    obtain ⟨hx,hv⟩ := dims hp
    obtain ⟨hn,he,_⟩ := C.factor_size hx
    have a := C.cancel hx hv ⟨le_rfl,hn⟩
    have b := C.cancel hx hv ⟨hn,le_rfl⟩
    rw [zero_mul] at a
    rw [he] at b
    have hm : C.warp P ∈ C.body := by rw [← C.image]; exact ⟨P,hp,rfl⟩
    rw [skin,mem_ofPred_eq,and_iff_right hm,border hp]
    simp only [warp,scale,a,b]
  apply Subset.antisymm
  · rintro _ ⟨P,hp,rfl⟩
    exact (h P hp.1).mpr hp
  intro Q hq
  obtain ⟨P,hp,rfl⟩ := (show Q ∈ C.warp '' box3 by rw [C.image]; exact hq.1)
  exact ⟨P,(h P hp).mp hq,rfl⟩
end Cap
#print axioms Cap.continuous
#print axioms Cap.image
#print axioms Cap.skin_image
end SaddleShell.DividerMotion
