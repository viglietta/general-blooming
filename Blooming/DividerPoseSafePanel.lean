import DividerPoseSafe

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

def Body (r : ℝ) : Set SaddlePolygon.Point := {x | |x.1| ≤ 1/r ∧ |x.2| ≤ r^6}

def Rim (R : Rail r) : Set SaddlePolygon.Point :=
  {x | ∃ t, |t-center R| ≤ 1/2 ∧ x = GuardChord.attachment r R.s R.I R.A t}

def Panel (R : Rail r) : Set SaddlePolygon.Point :=
  {z | ∃ x ∈ Rim R, ∃ y ∈ Body r, z ∈ _root_.segment ℝ x y}

private theorem bound_blend {a b x y u : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : |a*x + b*y| ≤ u := by
  rw [abs_le]
  constructor <;> linarith only [congrArg (· * u) hab,
    mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hb,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hb]

theorem convex_body (r : ℝ) : Convex ℝ (Body r) := by
  rintro p ⟨px,py⟩ u ⟨ux,uy⟩ a b ha hb e
  exact ⟨bound_blend px ux ha hb e,bound_blend py uy ha hb e⟩

theorem convex_rim (R : Rail r) : Convex ℝ (Rim R) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ a b ha hb e
  refine ⟨a*t+b*u,?_,?_⟩
  · rw [show a*t+b*u-center R = a*(t-center R)+b*(u-center R) by
      linarith only [congrArg (· * center R) e]]
    exact bound_blend ht hu ha hb e
  · ext <;> simp only [GuardChord.attachment,SaddleKin.line,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (· * (1/r^3 + R.s*r^10*R.I)) e]

theorem convex_panel (R : Rail r) : Convex ℝ (Panel R) := by
  rintro _ ⟨x,hx,y,hy,a,b,ha,hb,e,rfl⟩ _ ⟨u,hu,v,hv,c,d,hc,hd,f,rfl⟩ g h hg hh eq
  obtain ⟨p,hp,pq⟩ := (convex_rim R).exists_mem_add_smul_eq hx hu
    (mul_nonneg hg ha) (mul_nonneg hh hc)
  obtain ⟨q,hq,qr⟩ := (convex_body r).exists_mem_add_smul_eq hy hv
    (mul_nonneg hg hb) (mul_nonneg hh hd)
  refine ⟨p,hp,q,hq,g*a+h*c,g*b+h*d,by positivity,by positivity,?_,?_⟩
  · linarith only [eq,congrArg (g * ·) e,congrArg (h * ·) f]
  · rw [pq,qr]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem cut_mem {J : Type} (T : Strip r J) (M : T.Cut)
    (small : ∀ j, T.site j ≤ 1/(1000*r)) :
    convexHull ℝ (M.G : Set SaddlePolygon.Point) ⊆ Panel T.toRail := by
  refine convexHull_min ?_ (convex_panel _)
  have pr := T.small.pos
  have z : (0,0) ∈ Body r := by
    constructor <;> change |(0:ℝ)| ≤ _ <;> rw [abs_zero] <;> positivity
  have a : T.joint (1/2) ∈ Rim T.toRail :=
    ⟨center T.toRail+1/2,by rw [add_sub_cancel_left]; norm_num,rfl⟩
  have b : T.joint (-(1/2)) ∈ Rim T.toRail :=
    ⟨center T.toRail+ -(1/2),by rw [add_sub_cancel_left]; norm_num,rfl⟩
  intro x hx
  rcases M.original x hx with rfl|rfl|⟨j,hj,y,hy,hy',rfl⟩
  · exact ⟨_,a,_,z,left_mem_segment _ _ _⟩
  · exact ⟨_,b,_,z,left_mem_segment _ _ _⟩
  refine ⟨_,a,_,?_,right_mem_segment _ _ _⟩
  constructor
  · change |y| ≤ 1/r
    have e : 1/(1000*r) = (1/r)/1000 := by field_simp
    have big : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [T.small.tiny])
    rw [abs_le]
    constructor <;> linarith only [big,e,small j,T.first j,
      abs_le.mp (T.in_range hy hy'),T.small.drop 24 0]
  · have e : |T.s| ≤ 1 := by nlinarith [sq_abs T.s,T.sign,abs_nonneg T.s]
    change |T.s * (T.chordAt j).atX y| ≤ r^6
    linarith only [Pair.abs_prod e (T.sample_height hy hy' hj),
      T.small.drop 18 6,pow_pos pr 18]

variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

theorem panelL (l : Row I) :
    convexHull ℝ ((Z.board S).generators (.inl l)) ⊆ Panel ((Z.board S).row l) := by
  apply cut_mem _ ((Z.board S).bladeL l).toCut
  intro k
  exact (Nat.cast_le.mpr (place_le _ _)).trans S.right.room

theorem panelR (k : Col I) :
    convexHull ℝ ((Z.board S).generators (.inr k)) ⊆ Panel ((Z.board S).col k) := by
  apply cut_mem _ ((Z.board S).bladeR k).toCut
  intro l
  exact (Nat.cast_le.mpr (place_le _ _)).trans S.left.room

end FreeNet.Distributed.Twelve.Front
