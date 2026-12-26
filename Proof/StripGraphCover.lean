import StripGraphPlane

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {r : ℝ} {C : Set Point} {L G : Line}

def strip (C : Set Point) (L : Line) (r : ℝ) : Set XY :=
  {x | ∃ w, (w,x) ∈ C ∧ |w-L.eval x| ≤ r^140}

theorem band (cv : Convex ℝ C) (L : Line) (r : ℝ) : Convex ℝ (strip C L r) := by
  rintro x ⟨p,px,hp⟩ y ⟨q,qy,hq⟩ a b ha hb hab
  refine ⟨a*p+b*q,cv px qy ha hb hab,?_⟩
  rw [show a*p+b*q-L.eval (a • x + b • y) = a*(p-L.eval x)+b*(q-L.eval y) by
    simp [Line.eval]
    linear_combination L.c * hab]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)).trans
    (by rw [← add_mul,hab,one_mul])

def gentle (L : Line) := |L.u| ≤ 1 ∧ |L.v| ≤ 1

theorem slope_bound (h : gentle L) (x y : XY) :
    |L.eval x-L.eval y| ≤ 2*‖x-y‖ := by
  have a : |x.1-y.1| ≤ ‖x-y‖ := by simpa using norm_fst_le (x-y)
  have b : |x.2-y.2| ≤ ‖x-y‖ := by simpa using norm_snd_le (x-y)
  rw [show L.eval x-L.eval y = L.u*(x.1-y.1)+L.v*(x.2-y.2) by unfold Line.eval;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul h.1 a (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
    mul_le_mul h.2 b (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]

theorem witness (s : Pair.Small r) (h : gentle L) {x : XY} {p : Point}
    (m : p ∈ C) (e : gap (L.map x) p ≤ r^142) :
    ∃ y ∈ strip C L r, ‖x-y‖ < r^141 := by
  obtain ⟨u,v,w⟩ := SaddleMount.Strip.Positive.coord_error
    (SaddleKin.Frame.xyz (L.map x)) (SaddleKin.Frame.xyz p)
  have a : |L.eval x-p.1| ≤ r^142 := u.trans e
  have b : |x.1-p.2.1| ≤ r^142 := v.trans e
  have c : |x.2-p.2.2| ≤ r^142 := w.trans e
  have d : ‖x-p.2‖ ≤ r^142 := by
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,Real.norm_eq_abs] using And.intro b c
  refine ⟨p.2,⟨p.1,m,?_⟩,by linarith only [d,s.drop 142 141,pow_pos s.pos 141]⟩
  have k := slope_bound h x p.2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp k,d,s.drop 142 140,pow_pos s.pos 140]

theorem section_inside (back : ∀ p ∈ C, G.map p.2 = p) (e : Carrier)
    {x : XY} (hx : x ∈ interior (strip C L r)) :
    e.f (G.map x) ∈ relativeInterior (e.f '' C) := by
  have g : x ∈ interior (Prod.snd '' C) := by
    apply interior_mono _ hx
    rintro w ⟨k,b,_⟩
    exact ⟨(k,w),b,rfl⟩
  apply inside_image (C:=e.f '' C) (fun x => e.f (G.map x)) (fun p => (e.f.symm p).2) _ (by fun_prop) _ _ g
  · intro p q t
    have a := G.aff.after e.isom p q p t
    rw [show SaddlePolygon.Ortho.mix p q t = p+t • (q-p) by ext <;> simp [SaddlePolygon.Ortho.mix] <;> ring]
    dsimp only at a ⊢
    rw [a]
    ext <;> simp [mix3] <;> ring
  · intro p
    rw [Homeomorph.symm_apply_apply]
    rfl
  · intro p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2,⟨x,hx,rfl⟩,by rw [back x hx]⟩
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
      rw [back x hx]
      exact ⟨x,hx,rfl⟩

end FreeNet.Distributed.Twelve.Hinge.Graph
end
