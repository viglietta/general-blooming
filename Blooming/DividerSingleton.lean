import GuardChord

noncomputable section
namespace SaddleMount.DividerSingleton
open SaddlePolygon GuardChord

variable {r i j k t u a b x z s Y I A p w : ℝ} {f g : Line}

def early (r j t : ℝ) := j + r^24*t - r^26
def late (r k u : ℝ) := k + r^24*u + r^26

def tangent (r i j : ℝ) : Line :=
  chord (r^20*(j^2-i^2)) (2*r^20*j) j 0

def sample (r i j : ℝ) : Line :=
  chord (r^20*(j^2-i^2)) (2*r^20*j) j (-(3/128)*r^44)

def secant (f g : Line) (a b : ℝ) : Line :=
  chord (f.atX a) ((g.atX b - f.atX a)/(b-a)) a 0

theorem secant_left (f g : Line) (a b : ℝ) :
    (secant f g a b).atX a = f.atX a := by
  rw [secant,chord_at,sub_self,mul_zero,add_zero,add_zero]

theorem secant_right (h : a < b) (f g : Line) :
    (secant f g a b).atX b = g.atX b := by
  rw [secant,chord_at,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem line_difference (ha : f.atX a = g.atX a) (x : ℝ) :
    f.atX x - g.atX x = (f.m-g.m)*(x-a) := by
  unfold Line.atX at *
  linarith only [ha]

theorem sample_offset (r i j x : ℝ) :
    (sample r i j).atX x = (tangent r i j).atX x - (3/128)*r^44 := by
  unfold sample tangent
  rw [chord_at,chord_at]
  ring

structure Stations (r i j k t u : ℝ) : Prop where
  blade : |i| ≤ 1/r
  first : 1 ≤ j
  gap : j+1 ≤ k
  last : k ≤ 1/r
  wall₁ : |t| ≤ 4
  wall₂ : |u| ≤ 4

def Hit (r i j t s x z : ℝ) : Prop :=
  (∃ Y : ℝ, |Y| ≤ 1 ∧ x = j+r^24*t+r^28*Y) ∧
    |s*z - (tangent r i j).atX x| ≤ r^44/100

variable (S : Pair.Small r)
include S

theorem seed_width : r^26 ≤ (1/32)*r^24 := by
  linarith only [S.drop 26 24,pow_pos S.pos 26]

theorem on_old_chord (d : |x-(j+r^24*t)| ≤ r^26) (i s : ℝ) :
    let F := sample r i j
    F.graph s x ∈ convexHull ℝ {F.graph s (left r j t), F.graph s (right r j t)} := by
  dsimp only
  apply graph_between (a:=left r j t) (b:=right r j t) (convex_convexHull ℝ _)
  · unfold left
    linarith only [(abs_le.mp d).1,seed_width S]
  · unfold right
    linarith only [(abs_le.mp d).2,seed_width S]
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

theorem own_penalty (d : |x-(j+r^24*t)| ≤ r^26) (i : ℝ) :
    (1/4)*r^20*|x-j-r^24*t| - (1/32)*r^44 ≤
      (sample r i j).atX x - (tangent r i j).atX x := by
  rw [sample_offset,sub_sub]
  have h := mul_le_mul_of_nonneg_left (d.trans (seed_width S)) (pow_pos S.pos 20).le
  linarith only [h]

theorem early_distance (j t : ℝ) : |early r j t-(j+r^24*t)| ≤ r^26 := by
  rw [early,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (pow_pos S.pos 26)]

theorem late_distance (k u : ℝ) : |late r k u-(k+r^24*u)| ≤ r^26 := by
  rw [late,add_sub_cancel_left,abs_of_pos (pow_pos S.pos 26)]

theorem seed_penalties (hs : s*s = 1) (i j k t u : ℝ) :
    let P := (sample r i j).graph s (early r j t)
    let Q := (sample r i k).graph s (late r k u)
    (1/4)*r^20*|P.1-j-r^24*t| - (1/32)*r^44 ≤
      s*P.2 - (tangent r i j).atX P.1 ∧
    (1/4)*r^20*|Q.1-k-r^24*u| - (1/32)*r^44 ≤
      s*Q.2 - (tangent r i k).atX Q.1 := by
  simp only [Line.graph,← mul_assoc,hs,one_mul]
  exact ⟨own_penalty S (early_distance S j t) i,own_penalty S (late_distance S k u) i⟩

theorem at_station (h : |t| ≤ 4) (d : |x-(j+r^24*t)| ≤ r^26) :
    j-1/8 ≤ x ∧ x ≤ j+1/8 := by
  have e := Pair.abs_prod (abs_of_pos (pow_pos S.pos 24)).le h
  constructor <;> linarith only [abs_le.mp d,abs_le.mp e,S.drop 24 0,S.drop 26 0]

theorem bracket (h : j+1 ≤ k) (l : a ≤ j+1/8) (v : k-1/8 ≤ b) (i : ℝ) :
    let F := secant (sample r i j) (sample r i k) a b
    2*r^20*j ≤ F.m ∧ F.m ≤ 2*r^20*k := by
  have d : 0 < b-a := by linarith only [l,v,h]
  have e : 0 ≤ r^20*(k-j) :=
    mul_nonneg (pow_pos S.pos 20).le (by linarith only [h])
  change 2*r^20*j ≤ ((sample r i k).atX b - (sample r i j).atX a)/(b-a) ∧
    ((sample r i k).atX b - (sample r i j).atX a)/(b-a) ≤ 2*r^20*k
  rw [le_div_iff₀ d,div_le_iff₀ d,sample,sample,chord_at,chord_at]
  constructor
  · linarith only [mul_nonneg e (show 0 ≤ 2*b-j-k by linarith only [h,v])]
  · linarith only [mul_nonneg e (show 0 ≤ j+k-2*a by linarith only [h,l])]

theorem secant_error (atSeed : f.atX a = (sample r i j).atX a)
    (slope : |f.m - 2*r^20*j| ≤ 2*r^19) (dist : |x-a| ≤ 2*r^26) :
    |f.atX x - (sample r i j).atX x| ≤ r^44/1000 := by
  rw [line_difference atSeed]
  change |(f.m - 2*r^20*j)*(x-a)| ≤ r^44/1000
  apply (Pair.abs_prod slope dist).trans
  linarith only [S.drop 45 44,pow_pos S.pos 45]

theorem secant_depth (atSeed : f.atX a = (sample r i j).atX a)
    (slope : |f.m - 2*r^20*j| ≤ 2*r^19) (dist : |x-a| ≤ 2*r^26)
    (err : |s*z - (tangent r i j).atX x| ≤ r^44/100) :
    0 < s*z - f.atX x ∧ s*z - f.atX x < r^44 := by
  have e := secant_error S atSeed slope dist
  rw [sample_offset] at e
  constructor <;> linarith only [abs_le.mp e,abs_le.mp err,pow_pos S.pos 44]

theorem crossing_depth (D : Stations r i j k t u)
    (hit : Hit r i j t s x z ∨ Hit r i k u s x z) :
    let a := early r j t
    let b := late r k u
    let F := secant (sample r i j) (sample r i k) a b
    r^26/2 ≤ x-a ∧ r^26/2 ≤ b-x ∧ 0 < s*z-F.atX x ∧ s*z-F.atX x < r^44 := by
  let a := early r j t
  let b := late r k u
  let F := secant (sample r i j) (sample r i k) a b
  obtain ⟨_,a₁⟩ := at_station S D.wall₁ (early_distance S j t)
  obtain ⟨b₁,_⟩ := at_station S D.wall₂ (late_distance S k u)
  have gap : 1/2 ≤ b-a := by
    dsimp only [a,b]
    linarith only [D.gap,a₁,b₁]
  have ba : a < b := by linarith only [gap]
  obtain ⟨lo,hi⟩ := bracket S D.gap a₁ b₁ i
  have bound : 2*r^20*k ≤ 2*r^19 := by
    have h := tangent_bound S (i:=k) (by rw [abs_of_pos (by linarith [D.first,D.gap])]; exact D.last)
    exact (abs_le.mp h).2
  have nn : 0 ≤ 2*r^20*j := by
    have h := S.pos
    have j0 : 0 ≤ j := by linarith [D.first]
    positivity
  have ybound (Y : ℝ) (err : |Y| ≤ 1) : |r^28*Y| ≤ r^26/2 := by
    apply (Pair.abs_prod (abs_of_pos (pow_pos S.pos 28)).le err).trans
    linarith only [S.drop 28 26,pow_pos S.pos 28]
  have p26 := pow_pos S.pos 26
  rcases hit with ⟨⟨Y,hY,hx⟩,he⟩ | ⟨⟨Y,hY,hx⟩,he⟩
  · have e : |x-a-r^26| ≤ r^26/2 := by
      rw [show x-a-r^26 = r^28*Y by rw [hx]; unfold a early; ring]
      exact ybound Y hY
    have sl : |F.m - 2*r^20*j| ≤ 2*r^19 := by
      apply abs_le.mpr
      exact ⟨by linarith only [lo,nn,hi,bound],by linarith only [hi,bound,nn]⟩
    have dist : |x-a| ≤ 2*r^26 := abs_le.mpr (by constructor <;> linarith only [abs_le.mp e,p26])
    refine ⟨?_,?_,secant_depth S (secant_left _ _ _ _) sl dist he⟩
    · linarith only [abs_le.mp e]
    · linarith only [abs_le.mp e,gap,S.drop 26 0,p26]
  · have e : |x-b+r^26| ≤ r^26/2 := by
      rw [show x-b+r^26 = r^28*Y by rw [hx]; unfold b late; ring]
      exact ybound Y hY
    have sl : |F.m - 2*r^20*k| ≤ 2*r^19 := by
      apply abs_le.mpr
      exact ⟨by linarith only [lo,nn,bound],by linarith only [hi,lo,nn,bound]⟩
    have dist : |x-b| ≤ 2*r^26 := abs_le.mpr (by constructor <;> linarith only [abs_le.mp e,p26])
    refine ⟨?_,?_,secant_depth S (secant_right ba _ _) sl dist he⟩
    · linarith only [abs_le.mp e,gap,S.drop 26 0,p26]
    · linarith only [abs_le.mp e]

theorem two_singletons
    (D : Stations r i j k t u)
    (hs : s*s=1) (hI : |I| ≤ 2/r) (hA : |A| ≤ 2*r^39)
    (hp : 1 ≤ p) (hp' : p ≤ 501/500) (hw : |w| ≤ 1/2)
    (hit : Hit r i j t s x z ∨ Hit r i k u s x z) :
    let a := early r j t
    let b := late r k u
    let H := attachment r s I A (-reach r*p+w)
    let F := secant (sample r i j) (sample r i k) a b
    r^36/8 ≤ lever F s b H x ∧
      (x,z) ∈ interior (convexHull ℝ {(sample r i j).graph s a, (sample r i k).graph s b, H}) := by
  let a := early r j t
  let b := late r k u
  let H := attachment r s I A (-reach r*p+w)
  let F := secant (sample r i j) (sample r i k) a b
  obtain ⟨a₀,a₁⟩ := at_station S D.wall₁ (early_distance S j t)
  obtain ⟨b₀,b₁⟩ := at_station S D.wall₂ (late_distance S k u)
  obtain ⟨hv,hv'⟩ := attachment_range S hp hp' hw
  have T0 : 0 < reach r := by linarith only [reach_big S]
  have ha : H.1 ≤ a := by
    change -reach r*p+w ≤ early r j t
    linarith only [a₀,D.first,hv',T0]
  have run : b-H.1 ≤ 2*reach r := by
    change late r k u - (-reach r*p+w) ≤ 2*reach r
    linarith only [b₁,D.last,site_small S,reach_big S,hv]
  have aj : |j| ≤ 1/r := by
    rw [abs_of_pos (show 0 < j by linarith only [D.first])]
    linarith only [D.gap,D.last]
  have small : |-(3/128)*r^44| ≤ r^44 :=
    abs_le.mpr (by constructor <;> linarith only [pow_pos S.pos 44])
  have rise₀ := attachment_rise S hs hI hA aj (saddle_bound S D.blade aj)
    (tangent_bound S aj) small hv hv'
  have slope : (sample r i j).m ≤ F.m := (bracket S D.gap a₁ b₀ i).1
  have below : F.atX H.1 ≤ (sample r i j).atX H.1 := by
    apply sub_nonpos.mp
    rw [line_difference (show F.atX a = (sample r i j).atX a from secant_left _ _ _ _)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr slope) (sub_nonpos.mpr ha)
  have rise : r^10*reach r/2 ≤ s*H.2 - F.atX H.1 :=
    le_trans rise₀ (sub_le_sub_left below _)
  obtain ⟨l₁,l₂,l₃,l₄⟩ := crossing_depth S D hit
  have pr := S.pos
  have ax : a < x := sub_pos.mp (lt_of_lt_of_le (by positivity : 0 < r^26/2) l₁)
  have xb : x < b := sub_pos.mp (lt_of_lt_of_le (by positivity : 0 < r^26/2) l₂)
  have margin : 1*r^26/2 ≤ b-x := by rw [one_mul]; exact l₂
  have depth := lever_bound (by norm_num : (0:ℝ)<1) (pow_pos S.pos 10)
    (pow_pos S.pos 26) T0 (ha.trans_lt (ax.trans xb)) run margin rise
  rw [show 1*r^10*r^26/8 = r^36/8 by ring] at depth
  have ht : s*z-F.atX x < lever F s b H x :=
    l₄.trans_le (le_trans (by linarith only [S.drop 44 36,pow_pos S.pos 44] : r^44 ≤ r^36/8) depth)
  have h := strict_inside hs ha ax xb l₃ ht
  change (x,z) ∈ interior (triangle F s a b H) at h
  unfold triangle Line.graph F at h
  rw [secant_left,secant_right (ax.trans xb)] at h
  exact ⟨depth,h⟩

#print axioms own_penalty
#print axioms seed_penalties
#print axioms on_old_chord
#print axioms bracket
#print axioms two_singletons

end SaddleMount.DividerSingleton
