import KinematicAssembly

noncomputable section
namespace SaddleKin

abbrev Space := ℝ × ℝ × ℝ
def point (p : Space) : V := ⟨p.1,p.2.1,p.2.2⟩
def coords (p : V) : Space := (p.x,p.y,p.z)

private theorem bound_blend {a b x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : |a*x + b*y| ≤ R := by
  have h := congrArg (· * R) hab
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hb,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hb]

private def mixed (A B : Set Space) : Set Space :=
  {p | ∃ x ∈ A, ∃ y ∈ B, p ∈ segment ℝ x y}

private theorem convex_mixed {A B : Set Space} (ac : Convex ℝ A) (bc : Convex ℝ B) :
    Convex ℝ (mixed A B) := by
  rintro _ ⟨x,hx,y,hy,a,b,ha,hb,e,rfl⟩ _ ⟨u,hu,v,hv,c,d,hc,hd,f,rfl⟩ g h hg hh eq
  obtain ⟨p,hp,pq⟩ := ac.exists_mem_add_smul_eq hx hu (mul_nonneg hg ha) (mul_nonneg hh hc)
  obtain ⟨q,hq,qr⟩ := bc.exists_mem_add_smul_eq hy hv (mul_nonneg hg hb) (mul_nonneg hh hd)
  refine ⟨p,hp,q,hq,g*a+h*c,g*b+h*d,by positivity,by positivity,?_,?_⟩
  · linarith [congrArg (g * ·) e, congrArg (h * ·) f]
  · rw [pq,qr]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem decompose {A B : Set Space} (ha : A.Nonempty) (hb : B.Nonempty) :
    convexHull ℝ (A ∪ B) ⊆ mixed (convexHull ℝ A) (convexHull ℝ B) := by
  apply convexHull_min _ (convex_mixed (convex_convexHull ℝ A) (convex_convexHull ℝ B))
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rintro p (h|h)
  · exact ⟨p,subset_convexHull ℝ _ h,y,subset_convexHull ℝ _ hy,left_mem_segment _ _ _⟩
  · exact ⟨x,subset_convexHull ℝ _ hx,p,subset_convexHull ℝ _ h,right_mem_segment _ _ _⟩

namespace Side
variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ) (i : ℕ)

theorem convex_core : Convex ℝ {p : Space | d.Core s i (point p)} := by
  rintro p ⟨hp,yp,qp⟩ q ⟨hq,yq,qq⟩ a b ha hb hab
  refine ⟨?_,?_,?_⟩
  · have e := congrArg (· * (i:ℝ)) hab
    cases d <;> simp only [plane,leftPlane,rightPlane,point,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hp hq ⊢ <;>
      linarith [congrArg (a * ·) hp,congrArg (b * ·) hq]
  · have g := bound_blend yp yq ha hb hab
    cases d <;> exact g
  · have e : Q M K (point (a • p + b • q)) - M =
        a*(Q M K (point p) - M) + b*(Q M K (point q) - M) := by
      simp only [Q,point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [e]
    exact bound_blend qp qq ha hb hab

def endpoints : Set Space :=
  {coords (d.centerPt s i (center n T i - 1/2)), coords (d.centerPt s i (center n T i + 1/2))}

theorem hinge_hull {p : Space} (hp : p ∈ convexHull ℝ (d.endpoints s i)) :
    ∃ t, |t - center n T i| ≤ 1/2 ∧ point p = d.centerPt s i t := by
  unfold endpoints at hp
  rw [convexHull_pair] at hp
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  let l := center n T i - 1/2
  let r := center n T i + 1/2
  refine ⟨a*l+b*r,?_,?_⟩
  · unfold l r
    rw [abs_le]
    constructor <;> linarith [congrArg (· * center n T i) hab]
  · have e := congrArg (· * (d.mount s).I i) hab
    have f := congrArg (· * M) hab
    have g := congrArg (· * (K*(d.mount s).I i)) hab
    cases d <;> ext <;>
      simp only [point,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,centerPt,hinge,leftH,rightH,line,l,r] <;> linarith

theorem hull_panel {G : Set Space} (hne : G.Nonempty)
    (hg : ∀ x ∈ G, d.Core s i (point x)) {p : Space}
    (hp : p ∈ convexHull ℝ (d.endpoints s i ∪ G)) : d.Panel s i (point p) := by
  have he : (d.endpoints s i).Nonempty := Set.insert_nonempty _ _
  have hp := decompose he hne hp
  obtain ⟨x,hx,y,hy,a,b,ha,hb,hab,rfl⟩ := hp
  obtain ⟨t,ht,eq⟩ := d.hinge_hull s i hx
  have h : d.Core s i (point y) := convexHull_min (show G ⊆ {v | d.Core s i (point v)} from hg)
    (d.convex_core s i) hy
  refine ⟨b,t,point y,hb,by linarith,ht,h,?_⟩
  rw [← eq,show 1-b = a by linarith]
  rfl

end Side
end SaddleKin

#print axioms SaddleKin.Side.hull_panel
