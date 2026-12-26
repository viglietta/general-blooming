import StripSourceStation

namespace SaddleMount.Strip.Source.Station
open ExplicitNormal EffectivePlane FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.DividerSpine (Chain Cuts)

def base (s : ℚ) (k : ℕ) := rootPlane (supportRaw s) k
def pin (s : ℚ) (right : Bool) (k i : ℕ) := tangentPlane (base s k) (cutRaw s right i) k
def rim (s : ℚ) (right : Bool) (k N : ℕ) := tangentPlane (base s k) (rimRaw s right N) k

variable {s : ℚ} {right : Bool} {C : Chain} {k m : ℕ} {A : Cuts C m}

theorem base_spec (g : Ready s right A k) : ApproxRoot s k (rootBits k) (base s k) := by
  have p : 1 ≤ len (Z s) := by simp only [len,Z,inner]; nlinarith [sq_nonneg ((s:ℝ)^10)]
  have r : 1 ≤ Real.sqrt (len (Z s)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt p
  apply root_spec s (Real.sqrt (len (Z s)))⁻¹ (by positivity)
  · rw [(supportRaw_eq s).1]; rfl
  · rw [(supportRaw_eq s).2,supportOffset]; ring
  · have z := one_div_pos.mpr (pow_pos g.2.1.pos 3)
    have f : 0 < Real.sqrt (len (Z s)) := Real.sqrt_pos_of_pos (plane_pos s)
    rw [supportOffset,abs_of_pos (div_pos z f)]
    exact (div_le_self z.le r).trans ((offset_limit g.2.1 g.1).trans g.2.2.1)

theorem Chart.pin_spec (h : Chart s right C) (g : Ready s right A k) (j : Fin m) :
    Pin s right A j k (rootBits k) (base s k) (pin s right k (A.mark j)) := by
  let i := A.mark j
  let d := divisor s (rawCut C right i)
  let y := cutRaw s right i
  let q := (Real.sqrt (len (projected s (rawCut C right i))))⁻¹
  have p := divisor_props C s right i
  have eq : q • lift y.1 = d := by
    rw [(h.cut_eq i).1]
    rfl
  have f (u : ℝ) : inner (mark s right A j u) d = q*(y.2:ℝ) := by
    have id (a b c : R) (t w : ℝ) :
        inner a (t • (b - w • c)) = t*(inner a b - w*inner a c) := by
      simp [inner]; ring
    have e : inner (mark s right A j u) (rawCut C right i) = C.I (i+1)+1/2 := by
      rw [mark_eq]
      have := C.T_pos
      unfold i
      cases right <;> simp [inner,rawCut,Chain.cut] <;> field_simp <;> ring
    rw [(h.cut_eq i).2]
    unfold d divisor projected
    rw [id,mark_plane,e]
    rfl
  have v : box (5*C.T) (mark s right A j (C.exit i)) := by
    simpa only [atOffset,mul_zero,add_zero,i] using
      offset_box g.2.1 g.1 right A j (by simpa using C.width.le : |(0:ℝ)| ≤ C.w)
  have d₁ : box 1 d := by
    have e : err d 0 ≤ 1^2 := by rw [err,sub_zero,p.1,one_pow]
    simpa only [close,sub_zero] using err_close (by norm_num : (0:ℝ) ≤ 1) e
  have bound : |q*(y.2:ℝ)| ≤ 2^(k+4) := by
    rw [←f (C.exit i),pow_add]
    linarith only [box_inner v d₁,C.T_pos,g.2.2.1]
  obtain ⟨hn,hp,nx,ny,hb⟩ := tangent_spec (base_spec g) q (by unfold q; positivity) y
    (by rw [eq]; exact p.1) (by rw [eq]; exact p.2) bound
  rw [eq] at nx
  exact ⟨hn,hp,hb,nx,fun u b => test_error g.2.2.1 b (f u) nx ny⟩

theorem Chart.rim_spec (h : Chart s right C) (g : Ready s right A k) :
    Starts s right A k (rootBits k) (base s k) (rim s right k C.n) := by
  have root := base_spec g
  let p := rimRaw s right C.n
  let q := (size C s right)⁻¹
  have pos : 0 ≤ q := (inv_pos.mpr (line_size C s right).1).le
  have eq : q • lift p.1 = dir C s right := by rw [h.rim_eq.1]; rfl
  have e : q*(p.2:ℝ) = intercept C s right := by
    rw [h.rim_eq.2]; unfold q intercept; ring
  obtain ⟨hn,hp,nx,ny,hb⟩ := tangent_spec root q pos p
    (by rw [eq]; exact (direction C s right).1) (by rw [eq]; exact support_perp C s right)
    (by rw [e]; exact intercept_limit g.2.1 g.1 g.2.2.1 right)
  rw [eq] at nx
  rw [e] at ny
  have line : lineClose C s right (tolerance k) (rim s right k C.n) := by
    refine ⟨box_mono nx (normal_accuracy g.2.2.1),ny.trans ?_⟩
    apply (normal_accuracy g.2.2.1).trans
    exact div_le_div_of_nonneg_left (tol_positive k).le (by norm_num) (by linarith only [C.T_gt])
  exact ⟨hn,hp,line,hb,fun _ v w => g.seams root.1 v w hn hp line⟩

theorem Chart.design (h : Chart s right C) (g : Ready s right A k) :
    Design s right A k (rootBits k) (base s k) (rim s right k C.n) (pin s right k ∘ A.mark) := by
  have t := h.rim_spec g
  refine ⟨t,h.pin_spec g,fun u hu => ?_⟩
  obtain ⟨l,d,q,_⟩ := divider_traces g (base_spec g) (h.pin_spec g) hu
  exact ⟨l,d,q,t.2.2.2.2 _ d q⟩

theorem actual {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) (j : ℕ) :
    let S := explicit_scale I
    let k := shellBits (wire I) j
    let s := radial (wire I)
    let r := sourceRadius (wire I)
    let a := base s k
    ApproxRoot r k (rootBits k) a ∧
      Design r false (Z.rowCuts S) k (rootBits k) a (rim s false k S.leftChain.n)
        (pin s false k ∘ Z.rowMark) ∧
      Design r true (Z.colCuts S) k (rootBits k) a (rim s true k S.rightChain.n)
        (pin s true k ∘ Z.colMark) := by
  intro S k s r a
  have e : (s:ℝ) = r := radial_spec _
  have hl : Chart s false S.leftChain := by
    constructor
    · rw [e]; rfl
    · rw [e,show (sign false:ℝ) = 1 by simp [sign]]; rfl
  have hr : Chart s true S.rightChain := by
    constructor
    · rw [e]; rfl
    · rw [e,show (sign true:ℝ) = -1 by simp [sign]]; rfl
  obtain ⟨u,v⟩ := both_rims Z j
  change Ready r false (Z.rowCuts S) k at u
  change Ready r true (Z.colCuts S) k at v
  rw [←e] at u v ⊢
  exact ⟨base_spec u,hl.design u,hr.design v⟩

#print axioms actual
end SaddleMount.Strip.Source.Station
