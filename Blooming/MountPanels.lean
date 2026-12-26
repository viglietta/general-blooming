import MountWhole
import KinematicConvex

noncomputable section
namespace SaddleMount
open SaddleKin FreeNet

private def bandBox (r : ℝ) : Set (ℝ × ℝ) := {v | |v.1| ≤ 1/r ∧ |v.2| ≤ r^6}

private theorem band_convex (r : ℝ) : Convex ℝ (bandBox r) := by
  rintro x ⟨x₁,x₂⟩ y ⟨y₁,y₂⟩ a b ha hb hab
  exact ⟨Pair.blend_abs x₁ y₁ ha hb hab,Pair.blend_abs x₂ y₂ ha hb hab⟩

private theorem seg_convex {c : ℝ} {f : ℝ → ℝ}
    (h : ∀ a b x y : ℝ, a+b = 1 → f (a*x+b*y) = a*f x+b*f y) :
    Convex ℝ {v : ℝ × ℝ | |v.1-c| ≤ 1/2 ∧ v.2 = f v.1} := by
  rintro x ⟨x₁,x₂⟩ y ⟨y₁,y₂⟩ a b ha hb hab
  change |a*x.1+b*y.1-c| ≤ 1/2 ∧ a*x.2+b*y.2 = f (a*x.1+b*y.1)
  rw [x₂,y₂,h a b _ _ hab,show a*x.1+b*y.1-c = a*(x.1-c)+b*(y.1-c) by
    linarith only [congrArg (· * c) hab]]
  exact ⟨Pair.blend_abs x₁ y₁ ha hb hab,rfl⟩

private theorem segL (r i A : ℝ) : Convex ℝ (Pair.segmentL r i A) := by
  apply seg_convex (f := fun t => (Pair.hingeL r i A t).z)
  intro a b x y h
  simp only [Pair.hingeL,leftH,line]
  linarith only [congrArg (· * (1/r^3)) h,
    congrArg (· * (r^10*intercept i (2*r^20*i) (1/r^3) (r^10))) h]

private theorem segR (r i A : ℝ) : Convex ℝ (Pair.segmentR r i A) := by
  apply seg_convex (f := fun t => (Pair.hingeR r i A t).z)
  intro a b x y h
  simp only [Pair.hingeR,rightH,line]
  linarith only [congrArg (· * (1/r^3)) h,
    congrArg (· * (r^10*intercept i (2*r^20*i) (-(1/r^3)) (r^10))) h]

private def joined (A B : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ x ∈ A, ∃ y ∈ B, p ∈ segment ℝ x y}

private theorem joins {A B : Set (ℝ × ℝ)} (ac : Convex ℝ A) (bc : Convex ℝ B) :
    Convex ℝ (joined A B) := by
  rintro _ ⟨x,hx,y,hy,a,b,ha,hb,e,rfl⟩ _ ⟨u,hu,v,hv,c,d,hc,hd,f,rfl⟩ g h hg hh eq
  obtain ⟨p,hp,pq⟩ := ac.exists_mem_add_smul_eq hx hu (mul_nonneg hg ha) (mul_nonneg hh hc)
  obtain ⟨q,hq,qr⟩ := bc.exists_mem_add_smul_eq hy hv (mul_nonneg hg hb) (mul_nonneg hh hd)
  refine ⟨p,hp,q,hq,g*a+h*c,g*b+h*d,by positivity,by positivity,?_,?_⟩
  · linarith [congrArg (g * ·) e,congrArg (h * ·) f]
  · rw [pq,qr]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem reduce_hull {A B : Set (ℝ × ℝ)} {r : ℝ}
    (hr : 0 < r) (ac : Convex ℝ A) (an : A.Nonempty) (bc : B ⊆ bandBox r) :
    convexHull ℝ (A ∪ B) ⊆ joined A (bandBox r) := by
  apply convexHull_min _ (joins ac (band_convex r))
  obtain ⟨x,hx⟩ := an
  have h0 : ((0,0) : ℝ × ℝ) ∈ bandBox r := by
    simp only [bandBox,Set.mem_ofPred_eq,abs_zero]
    constructor <;> positivity
  rintro p (h|h)
  · exact ⟨p,h,(0,0),h0,left_mem_segment _ _ _⟩
  · exact ⟨x,hx,p,bc h,right_mem_segment _ _ _⟩

variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

private theorem core_boxL (l : L E) : coreL (d.build G j₀) l ⊆ bandBox d.r := by
  rintro ⟨y,z⟩ ⟨h0,h1,hz,hs⟩
  let p := (d.build G j₀).face l .g
  have D0 : p.Design d.r := (d.valid G j₀).design l .g
  have hy : |y| ≤ 1/d.r := by rw [abs_of_nonneg h0]; exact h1.trans d.jm
  have hl : p.lower y ≤ z := hs .g
  have h := d.small.pos
  have more : (1:ℝ)/d.r ≤ 7/d.r := by gcongr; norm_num
  refine ⟨hy,abs_le.mpr ⟨?_,hz⟩⟩
  change -(d.r^6) ≤ z
  unfold Pair.lower at hl
  linarith only [hl,abs_le.mp D0.h,abs_le.mp (D0.tangent D0.l D0.j (hy.trans more)),
    D0.penalty p.B (y-p.j),D0.drop 18 6,D0.drop 44 6,pow_pos h 6]

private theorem core_boxR (k : R V) : coreR (d.build G j₀) k ⊆ bandBox d.r := by
  rintro ⟨u,w⟩ ⟨h0,h1,hw,hs⟩
  let p := (d.build G j₀).face .s k
  have D0 : p.Design d.r := (d.valid G j₀).design .s k
  have hu : |u| ≤ 1/d.r := by rw [abs_of_nonneg h0]; exact h1.trans d.im
  have hh : w ≤ p.upper u := hs .s
  have h := d.small.pos
  have more : (1:ℝ)/d.r ≤ 7/d.r := by gcongr; norm_num
  refine ⟨hu,abs_le.mpr ⟨hw,?_⟩⟩
  change w ≤ d.r^6
  unfold Pair.upper at hh
  linarith only [hh,abs_le.mp D0.h,abs_le.mp (D0.tangent D0.k D0.i (hu.trans more)),
    D0.penalty p.A (u-p.i),D0.drop 18 6,D0.drop 44 6,pow_pos h 6]

private theorem seven {r : ℝ} (S : Pair.Small r) : 7*(1/r)*r^10 ≤ r^6 := by
  have h := S.pos
  rw [show 7*(1/r)*r^10 = 7*r^9 by field_simp]
  linarith only [S.drop 9 6,pow_pos h 9]

theorem panelL (l : L E) {i : ℕ} (hi : d.row l = (i:ℝ))
    (ha : d.A l = (Side.left.mount (Bridge.scale d.small)).A i)
    {y z : ℝ} (hp : (y,z) ∈ plateL d G j₀ l) :
    Side.left.Panel (Bridge.scale d.small) i ⟨((d.build G j₀).face l .g).x y z,y,z⟩ := by
  have ne : (Pair.segmentL d.r (d.row l) (d.A l)).Nonempty := by
    let t := center (1/d.r) (1/d.r^40) (d.row l)
    exact ⟨(t,(Pair.hingeL d.r (d.row l) (d.A l) t).z),by simp [Pair.segmentL,t]⟩
  have k := reduce_hull d.small.pos (segL _ _ _) ne (core_boxL d G j₀ l) (fullL d G j₀ l hp)
  let s := Bridge.scale d.small
  let A := (Side.left.mount s).A i
  have ilo : 1 ≤ (i:ℝ) := by rw [← hi]; exact (d.rows l).1
  have ine : 1 ≤ i := by exact_mod_cast ilo
  have ihi : (i:ℝ) ≤ 1/d.r := by rw [← hi]; linarith [(d.rows l).2,d.im]
  rw [hi,ha] at k
  obtain ⟨⟨t,h⟩,⟨ht,hh⟩,⟨u,w⟩,⟨hu,hw⟩,a,b,ha0,hb0,hab,e⟩ := k
  have ey : a*t+b*u = y := congrArg Prod.fst e
  have ez : a*h+b*w = z := congrArg Prod.snd e
  let H := Side.left.centerPt s i t
  change h = H.z at hh
  let q := 2*d.r^20*(i:ℝ)
  let K := d.r^10
  let P : SaddleKin.V := ⟨(i:ℝ) + alpha q K A * u + q*w,u,w⟩
  have core : Side.left.Core s i P :=
    (Side.left.core_input s ine ihi (seven d.small) (p := P) rfl hu hw).1
  have den := index_pos s (by linarith : 0 ≤ (i:ℝ)) ihi
  have plane : leftPlane i q K A H ∧ Q (1/d.r^3) K H = 0 :=
    (left_axis den.ne').mpr rfl
  have eh : H.x = (i:ℝ) + alpha q K A * t + q*h := by rw [hh]; exact plane.1
  refine ⟨b,t,P,hb0,by linarith only [hab,ha0],ht,core,?_⟩
  change (⟨d.row l + Pair.slope d.r (2*d.r^20*d.row l) (d.A l)*y +
    2*d.r^20*d.row l*z,y,z⟩ : SaddleKin.V) = add (sm (1-b) H) (sm b P)
  rw [hi,ha,show 1-b=a by linarith]
  ext
  · change (i:ℝ) + alpha q K A*y + q*z = a*H.x + b*((i:ℝ)+alpha q K A*u+q*w)
    rw [eh,← ey,← ez]
    linarith only [congrArg (· * (i:ℝ)) hab]
  · exact ey.symm
  · change z = a*H.z+b*w
    rw [← hh,ez]

theorem panelR (k : R V) {j : ℕ} (hj : d.col k = (j:ℝ))
    (hb : d.B k = (Side.right.mount (Bridge.scale d.small)).A j)
    {u w : ℝ} (hp : (u,w) ∈ plateR d G j₀ k) :
    Side.right.Panel (Bridge.scale d.small) j ⟨u,((d.build G j₀).face .s k).v u w,w⟩ := by
  have ne : (Pair.segmentR d.r (d.col k) (d.B k)).Nonempty := by
    let t := center (1/d.r) (1/d.r^40) (d.col k)
    exact ⟨(t,(Pair.hingeR d.r (d.col k) (d.B k) t).z),by simp [Pair.segmentR,t]⟩
  have h0 := reduce_hull d.small.pos (segR _ _ _) ne (core_boxR d G j₀ k) (fullR d G j₀ k hp)
  let s := Bridge.scale d.small
  let A := (Side.right.mount s).A j
  have jlo : 1 ≤ (j:ℝ) := by rw [← hj]; exact (d.cols k).1
  have jne : 1 ≤ j := by exact_mod_cast jlo
  have jhi : (j:ℝ) ≤ 1/d.r := by rw [← hj]; linarith [(d.cols k).2,d.jm]
  rw [hj,hb] at h0
  obtain ⟨⟨t,h⟩,⟨ht,hh⟩,⟨y,z⟩,⟨hy,hz⟩,a,b,ha0,hb0,hab,e⟩ := h0
  have eu : a*t+b*y = u := congrArg Prod.fst e
  have ew : a*h+b*z = w := congrArg Prod.snd e
  let H := Side.right.centerPt s j t
  change h = H.z at hh
  let q := 2*d.r^20*(j:ℝ)
  let K := d.r^10
  let P : SaddleKin.V := ⟨y,(j:ℝ) + alpha q K A * y - q*z,z⟩
  have core : Side.right.Core s j P :=
    (Side.right.core_input s jne jhi (seven d.small) (p := P) rfl hy hz).1
  have den := index_pos s (by linarith : 0 ≤ (j:ℝ)) jhi
  have plane : rightPlane j q K A H ∧ Q (1/d.r^3) K H = 0 :=
    (right_axis den.ne').mpr rfl
  have eh : H.y = (j:ℝ) + alpha q K A * t - q*h := by rw [hh]; exact plane.1
  refine ⟨b,t,P,hb0,by linarith only [hab,ha0],ht,core,?_⟩
  change (⟨u,d.col k + Pair.slope d.r (2*d.r^20*d.col k) (d.B k)*u -
    2*d.r^20*d.col k*w,w⟩ : SaddleKin.V) = add (sm (1-b) H) (sm b P)
  rw [hj,hb,show 1-b=a by linarith]
  ext
  · exact eu.symm
  · change (j:ℝ) + alpha q K A*u - q*w = a*H.y + b*((j:ℝ)+alpha q K A*y-q*z)
    rw [eh,← eu,← ew]
    linarith only [congrArg (· * (j:ℝ)) hab]
  · change w = a*H.z+b*z
    rw [← hh,ew]

#print axioms SaddleMount.panelL
#print axioms SaddleMount.panelR

end SaddleMount
