import ApproxStart
import ApproxPair
import IntegerTriangleAxis

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open Filter Topology ExplicitNormal EffectivePlane

theorem through_pair (a b : R) :
    ∃ u : R, len u = 1 ∧ inner a u = 0 ∧ inner b u = 0 := by
  by_cases h : a = 0
  · obtain ⟨v,t,s⟩ := Initial.perpendicular_one b
    exact ⟨v,t,by simp [h,inner],s⟩
  obtain ⟨s,t,d⟩ := scale_unit h
  obtain ⟨u,x,y,z⟩ := Initial.perpendicular_two _ b d
  have e : s * inner a u = 0 := by simpa [inner,mul_add,mul_assoc] using y
  exact ⟨u,x,(mul_eq_zero.mp e).resolve_left t,z⟩

def rear (c d x cd f m : V) (h : ℚ) : Triple :=
  let p := pencil cd c d f
  ⟨p,(m,dot x m),(cross p.1 m,h)⟩

theorem rear_tip {c d x cd : ℕ → V} {C D X : R}
    (hc : Near c C) (hd : Near d D) (hx : Near x X) (seed : Ready c d cd)
    (sep : C ≠ D) (Y : R) :
    ∃ y n m : ℕ → V, Near y Y ∧
      ∀ᶠ i in atTop, Face (c i) (d i) (y i) (n i) ∧ Seed (x i) (y i) (m i) := by
  obtain ⟨u,a,b,e⟩ := through_pair (C-Y) (D-Y)
  obtain ⟨v,g,k,l⟩ := Initial.perpendicular_two _ (X-Y) a
  have det : triple u v (crossR u v) ≠ 0 := by
    have t (w : R) : triple u v w = inner (crossR u v) w := by
      simp only [triple,crossR,inner]
      ring
    rw [t,Initial.lagrange,a,k,show inner v v = 1 from g]
    norm_num
  obtain ⟨f,_,nf,df⟩ := edge hc hd seed sep a b e
  obtain ⟨m,um,hm⟩ := Initial.unit_sequence g
  obtain ⟨h,_,_,hh⟩ := Real.exists_seq_rat_strictMono_tendsto (inner Y (crossR u v))
  have w : Tendsto (fun i =>
      lift (cross (pencil (cd i) (c i) (d i) (f i)).1 (m i))) atTop (𝓝 (crossR u v)) := by
    simpa only [lift_crossR] using cross_limit nf hm
  let p := fun i => rear (c i) (d i) (x i) (cd i) (f i) (m i) (h i)
  obtain ⟨good,lim⟩ := meet_limit (t:=p) nf hm w df (Initial.anchor hx hm l) hh det
  refine ⟨fun i => (p i).point,fun i => (p i).base.1,m,lim,?_⟩
  filter_upwards [good,seed] with i r s
  have z := Triple.hits r
  exact ⟨join (x:=f i) s z.1,um i,z.2.1.symm⟩

structure Caps (a b x w : V) where
  c : V
  d : V
  y : V
  z : V
  ac : V
  bd : V
  xy : V
  wz : V
  cdy : V
  cdz : V

namespace Caps
variable {a b x w : V} (p : Caps a b x w)

structure Valid : Prop where
  left : Seed a p.c p.ac
  right : Seed b p.d p.bd
  first : Face p.c p.d p.y p.cdy
  second : Face p.c p.d p.z p.cdz
  xy : Seed x p.y p.xy
  wz : Seed w p.z p.wz

theorem exits {nx nw : V} (h : p.Valid)
    (f : Face a b x nx) (g : Face a b w nw) :
    Boundary.Valid ⟨a,x,p.c,p.y,nx,p.ac,p.xy,p.cdy⟩ ∧
    Boundary.Valid ⟨b,x,p.d,p.y,nx,p.bd,p.xy,p.cdy⟩ ∧
    Boundary.Valid ⟨a,w,p.c,p.z,nw,p.ac,p.wz,p.cdz⟩ ∧
    Boundary.Valid ⟨b,w,p.d,p.z,nw,p.bd,p.wz,p.cdz⟩ :=
  ⟨⟨f.2,h.left,h.xy,h.first.2⟩,⟨f.last,h.right,h.xy,h.first.last⟩,
   ⟨g.2,h.left,h.wz,h.second.2⟩,⟨g.last,h.right,h.wz,h.second.last⟩⟩

end Caps

theorem rear_hubs {a b x w : ℕ → V} {A B X W : R}
    (ha : Near a A) (hb : Near b B) (hx : Near x X) (hw : Near w W)
    {C D : R} (sep : C ≠ D) (Y Z : R) :
    ∃ p : ∀ i, Caps (a i) (b i) (x i) (w i),
      Near (fun i => (p i).c) C ∧ Near (fun i => (p i).d) D ∧
      Near (fun i => (p i).y) Y ∧ Near (fun i => (p i).z) Z ∧
      (∀ᶠ i in atTop, (p i).Valid) := by
  obtain ⟨c,ac,_,hc,u⟩ := Initial.bridge ha ha C
  obtain ⟨d,bd,dc,hd,v⟩ := Initial.bridge hb hc D
  have t : Ready c d dc := v.mono fun _ k => ⟨k.2.1,k.2.2.symm⟩
  obtain ⟨y,cdy,xy,hy,l⟩ := rear_tip hc hd hx t sep Y
  obtain ⟨z,cdz,wz,hz,r⟩ := rear_tip hc hd hw t sep Z
  refine ⟨fun i => ⟨c i,d i,y i,z i,ac i,bd i,xy i,wz i,cdy i,cdz i⟩,hc,hd,hy,hz,?_⟩
  filter_upwards [u,v,l,r] with i h j q e
  exact ⟨h.1,j.1,q.1,e.1,q.2,e.2⟩

#print axioms rear_hubs
#print axioms Caps.exits

theorem spine_limit {a : ℕ → ℚ} {A : ℝ}
    (v : Tendsto (fun i => (a i : ℝ)) atTop (𝓝 A)) :
    Near (fun i => TrianglePair.start (a i)) (A,0,0) := by
  simpa only [Near,TrianglePair.start,lift,Rat.cast_zero] using
    (v.prodMk_nhds (tendsto_const_nhds (x:=((0:ℝ),(0:ℝ)))))

theorem tip_limit {x y : ℕ → ℚ} {X Y : ℝ} (s c : ℚ)
    (u : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 X))
    (v : Tendsto (fun i => (y i : ℝ)) atTop (𝓝 Y)) :
    Near (fun i => inPage c s (x i) (y i)) (X,c*Y,s*Y) := by
  simpa only [Near,inPage,lift,Rat.cast_mul] using
    (u.prodMk_nhds ((v.const_mul (c:ℝ)).prodMk_nhds (v.const_mul (s:ℝ))))

theorem tilted_initial {k : ℕ} (I : SingleCut.Instance k)
    {A B X Y U W : ℝ} (ab : A < B) (y0 : Y ≠ 0) (w0 : W ≠ 0)
    {C D : R} (sep : C ≠ D) (J K : R) :
    ∃ (s c : ℚ) (a b x y u w : ℕ → ℚ)
      (p : ∀ i, Caps (TrianglePair.start (a i)) (TrianglePair.start (b i))
        (inPage c s (x i) (y i)) (inPage 1 0 (u i) (w i))),
      Real.sin (TriangleTree.Book.Jacket.Grid.charted I).φ = (s:ℝ) ∧
      Real.cos (TriangleTree.Book.Jacket.Grid.charted I).φ = (c:ℝ) ∧
      s^2+c^2=1 ∧
      Near (fun i => TrianglePair.start (a i)) (A,0,0) ∧
      Near (fun i => TrianglePair.start (b i)) (B,0,0) ∧
      Near (fun i => inPage c s (x i) (y i)) (X,c*Y,s*Y) ∧
      Near (fun i => inPage 1 0 (u i) (w i)) (U,W,0) ∧
      Near (fun i => (p i).c) C ∧ Near (fun i => (p i).d) D ∧
      Near (fun i => (p i).y) J ∧ Near (fun i => (p i).z) K ∧
      (∀ᶠ i in atTop, a i < b i ∧ 0 < (y i:ℝ)*Y ∧ 0 < (w i:ℝ)*W ∧ (p i).Valid) := by
  obtain ⟨s,c,h,g,e⟩ := TriangleTree.Book.Jacket.Grid.charted_rational I
  obtain ⟨a,_,_,ha⟩ := Real.exists_seq_rat_strictMono_tendsto A
  obtain ⟨b,_,_,hb⟩ := Real.exists_seq_rat_strictMono_tendsto B
  obtain ⟨x,_,_,hx⟩ := Real.exists_seq_rat_strictMono_tendsto X
  obtain ⟨y,_,_,hy⟩ := Real.exists_seq_rat_strictMono_tendsto Y
  obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto U
  obtain ⟨w,_,_,hw⟩ := Real.exists_seq_rat_strictMono_tendsto W
  have f := tip_limit s c hx hy
  have r := tip_limit 0 1 hu hw
  simp only [Rat.cast_one,one_mul,Rat.cast_zero,zero_mul] at r
  obtain ⟨p,hc,hd,hj,hk,v⟩ := rear_hubs (spine_limit ha) (spine_limit hb) f r sep J K
  refine ⟨s,c,a,b,x,y,u,w,p,h,g,e,spine_limit ha,spine_limit hb,f,r,hc,hd,hj,hk,?_⟩
  have z := (hy.mul_const Y).eventually (lt_mem_nhds (mul_self_pos.mpr y0))
  have t := (hw.mul_const W).eventually (lt_mem_nhds (mul_self_pos.mpr w0))
  filter_upwards [v,z,t,tendsto_order.1 (hb.sub ha) |>.1 _ (sub_pos.mpr ab)] with i q l m d
  exact ⟨by exact_mod_cast (sub_pos.mp d),l,m,q⟩

#print axioms tilted_initial
end SaddleMount.TrianglePair.Approx
end
