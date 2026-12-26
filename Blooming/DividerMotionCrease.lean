import DividerMotionFaces

noncomputable section
namespace SaddleShell.DividerMotion
open Set Real Crease
variable {ι : Type} {μ t δ η ψ : ℝ} {A B : Plate μ t} {N X Y U V : Point}
  {J : Joint} {R : Blueprint ι}

namespace Plate.Face
def form (N : Point) : A.Face → Prop
  | .front | .back => Horizontal N
  | .strip i _ => Lateral (A.K i) t N

theorem read (l : A.Face) (S : Panel.Sized A.K μ t)
    (h : ∀ Z ∈ l.polygon, sqDist Z (A.E.f X) = sqDist Z (A.E.f Y)) :
    form (sub3 X Y) l := by
  have hh : ∀ P ∈ l.region, sqDist (placed t P) X = sqDist (placed t P) Y := by
    intro P hp
    have he := h (A.physical P) ⟨P,hp,rfl⟩
    unfold physical at he
    rw [A.E.rigid,A.E.rigid] at he
    exact he
  have hn : Normal l.region t (sub3 X Y) := by
    intro P hp Q hq
    have ha := hh P hp
    have hb := hh Q hq
    simp only [sqDist,placed,sub3] at ha hb ⊢
    linarith
  let M := A.model S A.F.corners
  cases l with
  | front => exact read_base M (p := 0) ⟨le_rfl,zero_le_one⟩ hn
  | back => exact read_base M (p := 1) ⟨zero_le_one,le_rfl⟩ hn
  | strip i _ => exact read_side M i hn

theorem unique {a b : A.Face}
    (hn : Proper N) (ha : form N a) (hb : form N b)
    (hh : (a.polygon ∩ b.polygon).Nonempty) : a = b := by
  have no_opposite : ¬((front (A := A)).polygon ∩ (back (A := A)).polygon).Nonempty := by
    rintro ⟨_,⟨P,hp,rfl⟩,⟨Q,hq,hf⟩⟩
    have h := A.physical_inj hf
    subst Q
    exact zero_ne_one ((show P.2.2 = 0 from hp.2).symm.trans hq.2)
  have ht := A.thick
  cases a <;> cases b
  · rfl
  · exact (no_opposite hh).elim
  · exact (base_side hn ht ha hb).elim
  · obtain ⟨R,hp,hq⟩ := hh
    exact (no_opposite ⟨R,hq,hp⟩).elim
  · rfl
  · exact (base_side hn ht ha hb).elim
  · exact (base_side hn ht hb ha).elim
  · exact (base_side hn ht hb ha).elim
  · rename_i i hi j hj
    have he := side_side hn ht hi hj ha hb
    have hij : i = j := by
      by_contra h
      exact (A.F.distinct_normals h).ne he
    subst j
    rfl

theorem same {a b : A.Face} (S : Panel.Sized A.K μ t)
    (hh : (a.polygon ∩ b.polygon).Nonempty)
    (hp : PlanarFace (a.polygon ∪ b.polygon)) : a = b := by
  obtain ⟨X,Y,hne,he⟩ := hp
  obtain ⟨x,rfl⟩ := A.E.onto X
  obtain ⟨y,rfl⟩ := A.E.onto Y
  exact unique (proper (E := A.E) hne)
    (a.read S (fun Z hz => he Z (.inl hz))) (b.read S (fun Z hz => he Z (.inr hz))) hh
end Plate.Face

theorem tangent_bound {s : ℝ} (ha : Initial ψ) (ht : 0 < t)
    (hb : 4*t < s) (hc : t^2 < s*inset ψ t t) :
    (1+|cos ψ|)*t < sin ψ*s := by
  rcases le_total ψ (5*π/9) with h|h
  · have hs := (initial_section (φ := ψ) ⟨ha.1,h⟩).2.2
    linarith only [hb,ht,mul_le_mul_of_nonneg_right hs (show 0 ≤ s by linarith),
      mul_le_mul_of_nonneg_right (abs_cos_le_one ψ) ht.le]
  have hg := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/2 by positivity)
    ha.2.le (by linarith [pi_pos] : π/2 ≤ ψ)
  rw [cos_pi_div_two] at hg
  rw [abs_of_nonpos hg]
  have eq : (1 + -cos ψ)*inset ψ t t = sin ψ*t := by
    unfold inset
    rw [← mul_div_assoc,div_eq_iff ha.sine.ne']
    linear_combination -t * sin_sq_add_cos_sq ψ
  apply lt_of_mul_lt_mul_right _ ht.le
  have hl := mul_lt_mul_of_pos_left hc (show 0 < 1 + -cos ψ by linarith)
  linarith only [hl,congrArg (s * ·) eq]

theorem projected {I : Side} (H : Side) (ha : Initial ψ) (ht : 0 < t)
    (h : Lateral I t (sub3 X Y)) (hn : Proper (sub3 X Y))
    (hb : 4*t < I.shift) (hc : t^2 < I.shift*inset ψ t t) :
    (1+|cos ψ|)*|radial H X Y| < sin ψ*|X.2.2 - Y.2.2| := by
  have hp : 0 < I.shift := by linarith
  obtain ⟨k,hk,hx,hy,hz,_⟩ := lateral_data hn ht h
  simp only [sub3] at hx hy hz
  have he := congrArg abs (eq_neg_of_add_eq_zero_left hz)
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos ht,abs_of_pos hp] at he
  have hu : |H.a*I.a+H.b*I.b| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · linarith [H.unit,I.unit,sq_nonneg (H.a+I.a),sq_nonneg (H.b+I.b)]
    · linarith [H.unit,I.unit,sq_nonneg (H.a-I.a),sq_nonneg (H.b-I.b)]
  have hr : |radial H X Y| ≤ |k| := by
    have eq : radial H X Y = -(k*(H.a*I.a+H.b*I.b)) := by
      simp only [radial,sectionAt,Side.slack]
      linear_combination -H.a * hx - H.b * hy
    rw [eq,abs_neg,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity))
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [mul_lt_mul_of_pos_right (tangent_bound ha ht hb hc) (abs_pos.mpr hk),
    congrArg (sin ψ * ·) he]

theorem Plate.Face.bound {e : A.Edge} {l : A.Face}
    (S : Panel.Sized A.K μ t) (ha : Initial ψ) (ht : A.Thin e)
    (he : -(A.K e).shift = inset ψ t t)
    (hn : Proper (sub3 X Y)) (h : form (sub3 X Y) l) :
    (1+|cos ψ|)*|Crease.radial (A.K e) X Y| < sin ψ*|X.2.2 - Y.2.2| := by
  have aux (hh : Horizontal (sub3 X Y)) :
      (1+|cos ψ|)*|Crease.radial (A.K e) X Y| < sin ψ*|X.2.2 - Y.2.2| := by
    have a := hh.1
    have b := hh.2
    simp only [sub3,sub_eq_zero] at a b
    have c : Crease.radial (A.K e) X Y = 0 := by simp [Crease.radial,sectionAt,a,b]
    rw [c,abs_zero,mul_zero]
    exact mul_pos ha.sine (abs_pos.mpr (vertical_ne hn (narrow_base hh)))
  cases l with
  | front => exact aux h
  | back => exact aux h
  | strip j hj =>
    have hb := ht j hj
    rw [he] at hb
    exact projected _ ha A.thick h hn
      (small_t (A.model S A.F.corners) j hj) hb

theorem disjoint_cones {r s z w : ℝ} (ha : Initial ψ)
    (hr : (1+|cos ψ|)*|r| < sin ψ*|z|) (hs : (1+|cos ψ|)*|s| < sin ψ*|w|)
    (he : r = s*cos ψ+w*sin ψ) (hf : z = s*sin ψ-w*cos ψ) : False := by
  have hg : s = r*cos ψ+z*sin ψ := by
    rw [he,hf]
    linear_combination -s * sin_sq_add_cos_sq ψ
  have b (x y a : ℝ) (h : x = y*cos ψ+a*sin ψ) : sin ψ*|a| ≤ |x|+|y| * |cos ψ| := by
    have hh := abs_sub x (y*cos ψ)
    rw [show x-y*cos ψ = a*sin ψ by linarith,abs_mul,abs_mul,abs_of_pos ha.sine] at hh
    linarith
  linarith only [hr,hs,b _ _ _ he,b _ _ _ hg]

theorem Joint.Fit.cross (F : J.Fit A B)
    (sa : Panel.Sized A.K μ t) (sb : Panel.Sized B.K μ t)
    (a : A.Face) (b : B.Face) : ¬PlanarFace (a.polygon ∪ b.polygon) := by
  rintro ⟨X,Y,hne,he⟩
  obtain ⟨x,rfl⟩ := A.E.onto X
  obtain ⟨y,rfl⟩ := A.E.onto Y
  obtain ⟨u,hu⟩ := B.E.onto (A.E.f x)
  obtain ⟨v,hv⟩ := B.E.onto (A.E.f y)
  have h := a.read sa (X := x) (Y := y) (fun Z hz => he Z (.inl hz))
  have k := b.read sb (X := u) (Y := v) (by rw [hu,hv]; exact fun Z hz => he Z (.inr hz))
  have hp := congrArg (fun Z => xy (J.frame Z)) hu.symm
  have hq := congrArg (fun Z => xy (J.frame Z)) hv.symm
  rw [F.left,F.right] at hp hq
  apply disjoint_cones J.initial
    (Plate.Face.bound sa J.initial F.pThin F.pShift (proper (E := A.E) hne) h)
    (Plate.Face.bound sb J.initial F.cThin F.cShift (proper (E := B.E) (X := u) (Y := v)
      (by rw [hu,hv]; exact hne)) k)
  · have l := congrArg Prod.fst hp
    have r := congrArg Prod.fst hq
    simp only [inLeaf,radial] at l r ⊢
    linarith
  · have l := congrArg Prod.snd hp
    have r := congrArg Prod.snd hq
    simp only [inLeaf,sectionAt,radial] at l r ⊢
    linarith

#print axioms Plate.Face.same
#print axioms Joint.Fit.cross
end SaddleShell.DividerMotion
