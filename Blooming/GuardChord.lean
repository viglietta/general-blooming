import PolygonClip
import Kinematics

noncomputable section
namespace SaddleMount.GuardChord
open SaddlePolygon

variable {a b s x z K T γ δ : ℝ} {H : Point} {f : Line}

def lever (f : Line) (s b : ℝ) (H : Point) (x : ℝ) :=
  (b-x)/(b-H.1) * (s*H.2 - f.atX H.1)

def edge (f : Line) (s b : ℝ) (H : Point) : Line :=
  let m := (s*H.2 - f.atX H.1)/(b-H.1)
  ⟨f.m - m, f.b + b*m⟩

theorem edge_eq (f : Line) (s b : ℝ) (H : Point) (x : ℝ) :
    (edge f s b H).atX x = f.atX x + lever f s b H x := by
  simp only [Line.atX,edge,lever,div_eq_mul_inv]
  ring

theorem edge_hinge (hs : s*s = 1) (h : H.1 < b) :
    (edge f s b H).graph s H.1 = H := by
  rw [Line.graph,edge_eq,lever,div_self (sub_pos.mpr h).ne',one_mul,
    add_sub_cancel,← mul_assoc,hs,one_mul]

theorem edge_tip (f : Line) (s b : ℝ) (H : Point) :
    (edge f s b H).graph s b = f.graph s b := by
  simp only [Line.graph,edge_eq,lever,sub_self,zero_div,zero_mul,add_zero]

def triangle (f : Line) (s a b : ℝ) (H : Point) :=
  convexHull ℝ {f.graph s a, f.graph s b, H}

theorem strict_inside (hs : s*s = 1) (h : H.1 ≤ a)
    (lo : a < x) (hi : x < b)
    (hz : 0 < s*z - f.atX x) (top : s*z - f.atX x < lever f s b H x) :
    (x,z) ∈ interior (triangle f s a b H) := by
  let U : Set Point := {p | a < p.1 ∧ p.1 < b ∧ f.atX p.1 < s*p.2 ∧
    s*p.2 < (edge f s b H).atX p.1}
  have op : IsOpen U := by
    simp only [U,Set.ofPred_and]
    repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> (try unfold Line.atX) <;> fun_prop
  have mem : (x,z) ∈ U := by
    refine ⟨lo,hi,sub_pos.mp hz,?_⟩
    rw [edge_eq]
    linarith
  refine interior_maximal ?_ op mem
  rintro ⟨v,w⟩ ⟨p,q,r,t⟩
  let C := triangle f s a b H
  have cv : Convex ℝ C := convex_convexHull _ _
  have ha : f.graph s a ∈ C := subset_convexHull ℝ _ (by simp)
  have hb : f.graph s b ∈ C := subset_convexHull ℝ _ (by simp)
  have hh : H ∈ C := subset_convexHull ℝ _ (by simp)
  apply vertical_between cv hs r.le t.le
  · exact graph_between cv p.le q.le ha hb
  · apply graph_between (g:=edge f s b H) cv (h.trans p.le) q.le
    · rwa [edge_hinge hs (h.trans_lt (lo.trans hi))]
    · rwa [edge_tip]

theorem lever_bound (g : 0 < γ) (k : 0 < K) (d : 0 < δ) (t : 0 < T)
    (hb : H.1 < b) (run : b-H.1 ≤ 2*T) (margin : γ*δ/2 ≤ b-x)
    (rise : K*T/2 ≤ s*H.2 - f.atX H.1) :
    γ*K*δ/8 ≤ lever f s b H x := by
  have pos : 0 < γ*δ/2 := by positivity
  have pos' : 0 < K*T/2 := by positivity
  rw [lever,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb)]
  calc
    _ ≤ γ*K*δ/8 * (2*T) := mul_le_mul_of_nonneg_left run (by positivity)
    _ = γ*δ/2 * (K*T/2) := by ring
    _ ≤ _ := mul_le_mul margin rise pos'.le (pos.le.trans margin)

variable {r j h m c t u v i I A b₀ lo hi Y : ℝ}

def reach (r : ℝ) := 1/r^40
def left (r j lo : ℝ) := j + r^24*(lo - 1/32)
def right (r j hi : ℝ) := j + r^24*(hi + 1/32)

def chord (h m j c : ℝ) : Line := ⟨m,h-m*j+c⟩

theorem chord_at (h m j c v : ℝ) :
    (chord h m j c).atX v = h + m*(v-j) + c := by
  simp [chord,Line.atX]
  ring

def attachment (r s I A v : ℝ) : Point :=
  (v, 1/r^3 + s*r^10*(SaddleKin.line I A v - v))

theorem attachment_left (r I A v : ℝ) :
    let H := SaddleKin.leftH (1/r^3) (r^10) I A v
    attachment r 1 I A v = (H.y,H.z) := by
  simp [attachment,SaddleKin.leftH]

theorem attachment_right (r I A v : ℝ) :
    let H := SaddleKin.rightH (1/r^3) (r^10) I A v
    attachment r (-1) I A v = (H.x,H.z) := by
  simp [attachment,SaddleKin.rightH]
  ring

variable (S : Pair.Small r)
include S

theorem reach_big : 100 ≤ reach r := by
  rw [reach,le_div_iff₀ (pow_pos S.pos 40)]
  linarith only [S.drop 40 0,pow_pos S.pos 40]

theorem site_small : 1/r ≤ reach r/100 := by
  have hr := S.pos
  have e : r^39*reach r = 1/r := by unfold reach; field_simp
  rw [← e]
  have b := mul_le_mul_of_nonneg_right (S.drop 39 0)
    (show 0 ≤ reach r by unfold reach; positivity)
  linarith only [b,reach_big S]

theorem height_small : 1/r^3 ≤ r^10*reach r/20 := by
  have hr := S.pos
  have e : r^37*reach r = 1/r^3 := by unfold reach; field_simp
  rw [← e]
  have b := mul_le_mul_of_nonneg_right (S.drop 37 10)
    (show 0 ≤ reach r by unfold reach; positivity)
  linarith only [b,show 0 < r^10 * reach r by unfold reach; positivity]

theorem attachment_range (hu : 1 ≤ u) (hu' : u ≤ 501/500) (ht : |t| ≤ 1/2) :
    -(11/10)*reach r ≤ -reach r*u+t ∧ -reach r*u+t ≤ -(9/10)*reach r := by
  have hp : 0 ≤ reach r := by linarith [reach_big S]
  constructor <;> linarith only [reach_big S,abs_le.mp ht,
    mul_le_mul_of_nonneg_left hu hp,mul_le_mul_of_nonneg_left hu' hp]

theorem sample_bounds (hj : 1 ≤ j) (hj' : j ≤ 1/r) (l : -4 ≤ lo) (h : hi ≤ 4) :
    0 < left r j lo ∧ right r j hi ≤ reach r/10 := by
  have d := pow_pos S.pos 24
  unfold left right
  constructor
  · linarith only [hj,mul_le_mul_of_nonneg_left l d.le,S.drop 24 0]
  · linarith only [hj',mul_le_mul_of_nonneg_left h d.le,S.drop 24 0,
      site_small S,reach_big S]

theorem sample_margin (l : lo ≤ t) (h : t ≤ hi) (err : |Y| ≤ 1) :
    left r j lo < j+r^24*t+r^28*Y ∧
    (1/32)*r^24/2 ≤ right r j hi - (j+r^24*t+r^28*Y) := by
  have d := pow_pos S.pos 24
  have e := pow_pos S.pos 28
  unfold left right
  constructor <;> linarith only [d,S.drop 28 24,
    mul_le_mul_of_nonneg_left l d.le,mul_le_mul_of_nonneg_left h d.le,
    mul_le_mul_of_nonneg_left (abs_le.mp err).1 e.le,
    mul_le_mul_of_nonneg_left (abs_le.mp err).2 e.le]

theorem power_gap : r^44 < (1/32)*r^10*r^24/8 := by
  rw [show (1/32)*r^10*r^24/8 = r^34/256 by ring]
  linarith only [S.drop 44 34,pow_pos S.pos 44]

theorem transverse_small (hI : |I| ≤ 2/r) (hA : |A| ≤ 2*r^39)
    (hv : |v| ≤ 11/10 * reach r) :
    |SaddleKin.line I A v| ≤ reach r/20 := by
  have hr := S.pos
  have e : r^39*reach r = 1/r := by unfold reach; field_simp
  have b := Pair.abs_prod hA hv
  rw [show (2:ℝ)*r^39*(11/10*reach r) = (11/5)*(1/r) by rw [← e]; ring] at b
  rw [show (2:ℝ)/r = 2*(1/r) by ring] at hI
  unfold SaddleKin.line
  apply (abs_add_le _ _).trans
  linarith only [hI,b,site_small S,reach_big S]

theorem level_small (hj : |j| ≤ 1/r) (hh : |h| ≤ 2*r^18)
    (hm : |m| ≤ 2*r^19) (hc : |c| ≤ r^44) (hv : |v| ≤ 11/10 * reach r) :
    |(chord h m j c).atX v| ≤ r^10 * reach r/5 := by
  have hr := pow_pos S.pos 10
  have low : |m| ≤ r^10/20 := by linarith only [hm,S.drop 19 10,hr]
  have dx : |v-j| ≤ 2*reach r := by
    linarith only [abs_sub v j,hj,hv,site_small S,reach_big S]
  have mul := Pair.abs_prod low dx
  have c₀ := mul_le_mul_of_nonneg_left (reach_big S) hr.le
  rw [chord_at]
  linarith only [mul,c₀,hr,hh,hc,S.drop 18 10,S.drop 44 10,
    abs_add_le h (m*(v-j)),abs_add_le (h+m*(v-j)) c]

theorem attachment_rise (hs : s*s=1) (hI : |I| ≤ 2/r) (hA : |A| ≤ 2*r^39)
    (hj : |j| ≤ 1/r) (hh : |h| ≤ 2*r^18) (hm : |m| ≤ 2*r^19) (hc : |c| ≤ r^44)
    (hv : -(11/10)*reach r ≤ v) (hv' : v ≤ -(9/10)*reach r) :
    r^10*reach r/2 ≤ s * (attachment r s I A v).2 - (chord h m j c).atX v := by
  have pr := S.pos
  have k := pow_pos pr 10
  have T0 : 0 < reach r := by linarith [reach_big S]
  have av : |v| ≤ 11/10 * reach r := abs_le.mpr (by constructor <;> linarith)
  have e := (abs_le.mp (transverse_small S hI hA av)).1
  have a := (abs_le.mp (level_small S hj hh hm hc av)).2
  have n : -1 ≤ s := by nlinarith [sq_nonneg (s+1)]
  have b := mul_le_mul_of_nonneg_right n (show 0 ≤ 1/r^3 by positivity)
  simp only [attachment]
  rw [show s * (1/r^3 + s*r^10*(SaddleKin.line I A v - v)) =
    s * (1/r^3) + (s*s)*r^10*(SaddleKin.line I A v - v) by ring,hs]
  linarith only [b,height_small S,a,mul_le_mul_of_nonneg_left e k.le,
    mul_le_mul_of_nonneg_left hv' k.le,mul_pos k T0]

inductive Crossing (r c e : ℝ) : Prop where
  | ordinary (offset : c = -(3/128)*r^44) (error : |e| ≤ r^44/100)
  | guard (wall : ℝ) (pos : 0 < wall) (small : wall ≤ r^44)
      (offset : c = wall/40) (lo : wall/5 ≤ e) (hi : e ≤ r^44)

theorem Crossing.bounds {e : ℝ} (E : Crossing r c e) :
    |c| ≤ r^44 ∧ 0 < e-c ∧ e-c ≤ r^44 := by
  have p := pow_pos S.pos 44
  cases E with
  | ordinary hc he =>
    obtain ⟨l,h⟩ := abs_le.mp he
    rw [abs_le]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  | guard w hw h hc le hi =>
    rw [abs_le]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem cap_removed
    (hs : s*s=1) (hI : |I| ≤ 2/r) (hA : |A| ≤ 2*r^39)
    (hj : 1 ≤ j) (hj' : j ≤ 1/r) (hh : |h| ≤ 2*r^18) (hm : |m| ≤ 2*r^19)
    (hu : 1 ≤ u) (hu' : u ≤ 501/500) (hi₀ : |i| ≤ 1/2)
    (hl : -4 ≤ lo) (hr : hi ≤ 4) (lt : lo ≤ t) (th : t ≤ hi)
    (hY : |Y| ≤ 1) (hx : x = j + r^24*t + r^28*Y)
    (hc : Crossing r c (s*z - (h + m*(x-j)))) :
    let H := attachment r s I A (-reach r*u+i)
    let f := chord h m j c
    let a := left r j lo
    let b := right r j hi
    (1/32)*r^10*r^24/8 ≤ lever f s b H x ∧
      (x,z) ∈ interior (triangle f s a b H) := by
  obtain ⟨lc,rc⟩ := sample_bounds S hj hj' hl hr
  have marg := sample_margin (j:=j) S lt th hY
  rw [←hx] at marg
  obtain ⟨vl,vr⟩ := attachment_range S hu hu' hi₀
  obtain ⟨lift,cl,cr⟩ := hc.bounds S
  have hj0 : |j| ≤ 1/r := by rw [abs_of_pos (by linarith : 0 < j)]; exact hj'
  have rise := attachment_rise S hs hI hA hj0 hh hm lift vl vr
  have hp : 0 < reach r := by linarith [reach_big S]
  have pos := pow_pos S.pos 24
  have hi' : x < right r j hi := by linarith only [marg.2,pos]
  have p : -reach r*u+i ≤ left r j lo := by linarith only [vr,hp,lc]
  have q : -reach r*u+i < right r j hi := p.trans_lt (marg.1.trans hi')
  have run : right r j hi - (-reach r*u+i) ≤ 2 * reach r := by linarith only [vl,rc,hp]
  have depth := lever_bound (γ:=1/32) (H:=attachment r s I A (-reach r*u+i))
    (by norm_num) (pow_pos S.pos 10) pos hp q run marg.2 rise
  refine ⟨depth,strict_inside hs p marg.1 hi' ?_ ?_⟩
  · rw [chord_at]
    linarith only [cl]
  · rw [chord_at]
    linarith only [cr,power_gap S,depth]

omit S in
theorem left_sample (h l j c x : ℝ) :
    (chord h l j c).graph 1 x = (x, h+l*(x-j)+c) := by
  rw [Line.graph,chord_at,one_mul]

omit S in
theorem right_sample (h k i c x : ℝ) :
    (chord (-h) k i c).graph (-1) x = (x,h-k*(x-i)-c) := by
  rw [Line.graph,chord_at]
  congr 1
  ring

theorem slope_bound (hb : |b₀| ≤ 2/r) : |b₀ / reach r| ≤ 2*r^39 := by
  have hr := S.pos
  have hp : 0 < reach r := by linarith [reach_big S]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,show 2*r^39*reach r = 2/r by
    unfold reach
    field_simp]
  exact hb

theorem tangent_bound (hi : |i| ≤ 1/r) : |2*r^20*i| ≤ 2*r^19 := by
  have hr := S.pos
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*r^20)]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*r^20)).trans
  exact le_of_eq (by field_simp)

theorem saddle_bound (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) :
    |r^20*(j^2-i^2)| ≤ 2*r^18 := by
  have hr := S.pos
  have b (x : ℝ) (hx : |x| ≤ 1/r) : |x^2| ≤ (1/r)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have k := (abs_sub (j^2) (i^2)).trans (add_le_add (b j hj) (b i hi))
  rw [abs_mul,abs_of_pos (pow_pos hr 20)]
  apply (mul_le_mul_of_nonneg_left k (pow_pos hr 20).le).trans
  exact le_of_eq (by field_simp; ring)

theorem intercept_bound {k : ℝ} (hs : s*s=1) (hi : |i| ≤ 1/r) (hk : |k| ≤ 2*r^19) :
    |SaddleKin.intercept i k (s*(1/r^3)) (r^10)| ≤ 2/r := by
  have hr := S.pos
  have s1 : |s| = 1 := (sq_eq_one_iff.mp (by rw [sq_abs,sq,hs] : |s|^2 = 1)).resolve_right
    (by linarith [abs_nonneg s])
  have e : |s*(1/r^3)| = 1/r^3 := by
    rw [abs_mul,s1,one_mul,abs_of_pos (by positivity)]
  have c := Pair.abs_prod hk e.le
  rw [show 2*r^19*(1/r^3) = 2*r^16 by field_simp] at c
  have d := Pair.abs_prod hk (abs_of_pos (pow_pos hr 10)).le
  rw [show 2*r^19*r^10 = 2*r^29 by ring] at d
  have den : 3/4 ≤ SaddleKin.D k (r^10) := by
    unfold SaddleKin.D
    linarith only [S.drop 29 0,(abs_le.mp d).2]
  have hr' : 1 ≤ 1/r := by rw [le_div_iff₀ hr]; linarith [S.tiny]
  unfold SaddleKin.intercept
  rw [abs_div,abs_of_pos (show 0 < SaddleKin.D k (r^10) by linarith only [den]),
    div_le_iff₀ (by linarith only [den])]
  apply (abs_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 2/r))
  rw [show (2:ℝ)/r=2*(1/r) by ring]
  linarith only [hr',hi,c,S.drop 16 0]

omit S in

theorem in_blade {G : Set Point} (l : f.graph s a ∈ G) (r : f.graph s b ∈ G) (h : H ∈ G)
    (p : (x,z) ∈ interior (triangle f s a b H)) : (x,z) ∈ interior (convexHull ℝ G) := by
  apply interior_mono _ p
  change convexHull ℝ {f.graph s a,f.graph s b,H} ⊆ convexHull ℝ G
  refine convexHull_mono ?_
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact l
  · exact r
  · exact h

#print axioms attachment_rise
#print axioms cap_removed
#print axioms in_blade

#print axioms strict_inside
#print axioms lever_bound
end SaddleMount.GuardChord
