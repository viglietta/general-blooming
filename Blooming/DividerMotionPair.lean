import DividerMotionBlueprint
import PolygonOrthoMetric
import ShellCreaseFit

noncomputable section
namespace SaddleShell.DividerMotion.Original
open Set SaddlePolygon.Boundary SaddlePolygon.Ortho

variable (A : Original) (i : A.Edge)

def seg (u : ℝ) := mix3 (A.corner i false) (A.corner i true) u

theorem seg_zero : A.seg i 0 = A.corner i false := by simp [seg,mix3]
theorem seg_one : A.seg i 1 = A.corner i true := by simp [seg,mix3]

theorem seg_read {μ : ℝ} (h : A.polygon.Margin μ) (u : ℝ) :
    A.seg i u = A.frame.f ((A.polygon.namedCorners A.start h 0).edge i u 0) := by
  simp only [seg,corner,ite_true,Bool.false_eq_true,ite_false,Outline.namedEdge]
  rw [← Placement.affine]
  simp [mix3]

theorem seg_inj : Function.Injective (A.seg i) := by
  obtain ⟨μ,hμ,hm⟩ := A.polygon.tolerance
  have h := hm μ ⟨hμ,le_rfl⟩
  have F := A.polygon.namedPanel A.start h 0 (fun j => by simp; positivity)
  intro u v he
  rw [A.seg_read i h,A.seg_read i h] at he
  exact (A.polygon.namedCorners A.start h 0).edge_inj F i
    ⟨le_rfl,zero_le_one⟩ (A.frame.injective he)

theorem foot_iff (P : Point) :
    P ∈ A.foot i ↔ ∃ u ∈ UnitRange, A.seg i u = P := by
  obtain ⟨μ,hμ,hm⟩ := A.polygon.tolerance
  have h := hm μ ⟨hμ,le_rfl⟩
  let C := A.polygon.namedCorners A.start h 0
  have F := A.polygon.namedPanel A.start h 0 (fun j => by simp; positivity)
  have hz : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  constructor
  · rintro ⟨z,hz',hs,rfl⟩
    have h0 := (A.polygon.namedFront A.start 0 z).mpr hz'
    obtain ⟨u,hu,hx,hy⟩ := (F.edge_exact (C.l i) (C.r i) (C.distinct i)
      hz (x := z.1) (y := z.2)).mp ⟨h0,hs⟩
    refine ⟨u,hu,?_⟩
    rw [A.seg_read i h]
    exact congrArg A.frame.f (Prod.ext hx.symm (Prod.ext hy.symm rfl))
  · rintro ⟨u,hu,rfl⟩
    have he := C.edge_on F i hu hz
    exact ⟨((C.edge i u 0).1,(C.edge i u 0).2.1),
      (A.polygon.namedFront A.start 0 _).mp he.1,he.2,(A.seg_read i h u).symm⟩

theorem corner_mem (b : Bool) : A.corner i b ∈ A.foot i := by
  rw [A.foot_iff]
  cases b
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,A.seg_zero i⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,A.seg_one i⟩

theorem interpolate (s t u : ℝ) :
    mix3 (A.seg i s) (A.seg i t) u = A.seg i ((1-u)*s + u*t) := by
  simp only [seg,mix3,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

variable (B : Original) (j : B.Edge)

theorem endpoints (he : A.foot i = B.foot j) :
    ∃ e : Equiv.Perm Bool, ∀ b, A.corner i b = B.corner j (e b) := by
  have h (b : Bool) := (B.foot_iff j _).mp (he ▸ A.corner_mem i b)
  have k (b : Bool) := (A.foot_iff i _).mp (he.symm ▸ B.corner_mem j b)
  obtain ⟨s,hs,es⟩ := h false
  obtain ⟨t,ht,et⟩ := h true
  obtain ⟨u,hu,eu⟩ := k false
  obtain ⟨v,hv,ev⟩ := k true
  have r (z : ℝ) : A.seg i z = B.seg j ((1-z)*s + z*t) := by
    rw [← B.interpolate,es,et]
    rfl
  rw [r,← B.seg_zero j] at eu
  rw [r,← B.seg_one j] at ev
  have h0 := B.seg_inj j eu
  have h1 := B.seg_inj j ev
  rcases le_total s t with hl | hl
  · have a : s = 0 := by linarith [hs.1,mul_nonneg hu.1 (sub_nonneg.mpr hl)]
    have b : t = 1 := by linarith [ht.2,mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hl)]
    rw [a,B.seg_zero] at es
    rw [b,B.seg_one] at et
    refine ⟨Equiv.refl _,?_⟩
    rintro (_|_)
    · exact es.symm
    · exact et.symm
  · have a : t = 0 := by linarith [ht.1,mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hl)]
    have b : s = 1 := by linarith [hs.2,mul_nonneg hv.1 (sub_nonneg.mpr hl)]
    rw [b,B.seg_one] at es
    rw [a,B.seg_zero] at et
    refine ⟨Equiv.swap true false,?_⟩
    rintro (_|_)
    · simpa using es.symm
    · simpa using et.symm

structure Support (C : Point → Point) : Prop where
  height : ∀ P, (C (A.frame.f P)).2.1 = P.2.2
  zero : ∀ X ∈ A.foot i, (C X).1 = 0
  positive : ∀ X ∈ A.front, 0 ≤ (C X).1

variable {A B i j} {C : Point → Point}
theorem Support.section_eq (h : A.Support i C)
    (hr : ∀ P Q, sqDist (C P) (C Q) = sqDist P Q) (P : Point) :
    xy (C (A.frame.f P)) = sectionAt (A.side i) P := by
  let T (Y : Point) := C (A.frame.f Y)
  have rigid (X Y) : sqDist (T X) (T Y) = sqDist X Y := (hr _ _).trans (A.frame.rigid _ _)
  have ht (X) : (T X).2.1 = X.2.2 := h.height X
  have aff (X Y) (a : ℝ) : T (mix3 X Y a) = mix3 (T X) (T Y) a := by
    apply Placement.dist_zero
    rw [Placement.mix_dist,rigid,rigid,rigid,← Placement.mix_dist]
    simp [sqDist]
  let I : Iso := {
    f := fun p => ((T (p.1,p.2,0)).1,(T (p.1,p.2,0)).2.2)
    affine := by
      intro p q a
      have e : T ((mix p q a).1,(mix p q a).2,0) =
          mix3 (T (p.1,p.2,0)) (T (q.1,q.2,0)) a := by
        rw [← aff]
        simp [mix3,mix]
      rw [e]
      rfl
    metric := by
      intro p q
      have e := rigid (p.1,p.2,0) (q.1,q.2,0)
      simp only [sqDist,ht,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at e
      exact e }
  have fst : (T P).1 = (I.f (P.1,P.2.1)).1 := by
    have e := rigid P (P.1,P.2.1,0)
    simp only [sqDist,ht,sub_zero,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at e
    change (T P).1 = (T (P.1,P.2.1,0)).1
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((T P).2.2-(T (P.1,P.2.1,0)).2.2)]))
  refine Prod.ext (fst.trans ?_) (ht P)
  refine (I.signed A.polygon (A.polygon.labels A.start i) ?_ ?_ ?_ 0 (P.1,P.2.1)).symm
  · exact h.zero _ (A.corner_mem i false)
  · rw [← A.polygon.labels_next]
    exact h.zero _ (A.corner_mem i true)
  · exact fun z hz => h.positive _ ⟨z,hz,rfl⟩

theorem unreflect (φ : ℝ) (P : Point) :
    xy P = inLeaf φ (Placement.reflected φ P).1 (Placement.reflected φ P).2.1 := by
  simp only [xy,Placement.reflected,inLeaf,Prod.mk.injEq]
  constructor
  · linear_combination -P.1 * Real.sin_sq_add_cos_sq φ
  · linear_combination -P.2.1 * Real.sin_sq_add_cos_sq φ

def Pair.of_foot (A B : Original) (J : Joint) (i : A.Edge) (j : B.Edge)
    (ha : A.Support i J.frame)
    (hb : B.Support j (Placement.reflected J.start ∘ J.frame))
    (he : A.foot i = B.foot j) : A.Pair B J where
  i := i
  j := j
  ends := (A.endpoints i B j he).choose
  left := ha.section_eq J.rigid
  right P := by
    have e := hb.section_eq (fun X Y =>
      (Placement.reflected_rigid J.start _ _).trans (J.rigid X Y)) P
    rw [unreflect J.start]
    have f := congrArg Prod.fst e
    have g := congrArg Prod.snd e
    exact congrArg₂ (inLeaf J.start) f g
  matching := (A.endpoints i B j he).choose_spec

#print axioms Pair.of_foot
end SaddleShell.DividerMotion.Original
