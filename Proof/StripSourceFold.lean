import StripSourcePins

noncomputable section
namespace SaddleMount.Strip.Source
open EffectivePlane ExplicitNormal
open EffectivePlane (residual)

variable {a b n : Plane} {x y : R}

theorem develop_twice (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (x : R) : develop a b (develop a b x) = x := by
  let k := pole a b
  have g : 0 < (dot k.1 k.1:ℝ) := by exact_mod_cast positive (pole_ne ha hb ne)
  have q (r : ℝ) : residual k (x-r • lift k.1) = residual k x-r*(dot k.1 k.1:ℝ) := by
    rw [←lift_dot]; simp [EffectivePlane.residual,inner]; ring
  have h : residual k (develop a b x) = -residual k x := by
    change residual k (x-(2*residual k x / (dot k.1 k.1:ℝ)) • lift k.1) = _
    rw [q,div_mul_cancel₀ _ g.ne']
    ring
  change develop a b x - (2*residual k (develop a b x)/(dot k.1 k.1:ℝ)) • lift k.1 = x
  rw [h,mul_neg,neg_div,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel x _

def push : List Plane → Plane → Plane → Plane
  | [], _, n => n
  | b :: bs, a, n => push bs b (rotatePlane a b n)

theorem push_residual (bs : List Plane) (a n : Plane) (x : R) :
    residual (push bs a n) x = residual n (unfoldPoint bs a x) := by
  induction bs generalizing a n with
  | nil => rfl
  | cons b bs ih => rw [push,unfoldPoint,res_develop,ih]

theorem push_props (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) :
    let v := last bs a
    let q := push bs a n
    dot v.1 v.1 = 1 ∧ dot q.1 q.1 = 1 ∧ dot q.1 v.1 = 0 := by
  induction bs generalizing a n with
  | nil => exact ⟨ha,hn,hp⟩
  | cons b bs ih =>
    apply ih h.1 h.2.2.2
    · rw [rotatePlane_tangent h.2.1 hp,rotate_inner (unit_ne ha) (sum_ne h.2.1),hn]
    · rw [rotatePlane_tangent h.2.1 hp]
      have rel := rotate_inner (unit_ne ha) (sum_ne h.2.1) n.1 a.1
      rwa [rotate_normal ha h.1 (sum_ne h.2.1),hp] at rel

theorem fold_point (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (p : residual a x = 0) : ∃ y, residual (last bs a) y = 0 ∧ unfoldPoint bs a y = x := by
  induction bs generalizing a x with
  | nil => exact ⟨x,p,rfl⟩
  | cons b bs ih =>
    have e := develop_twice ha h.1 h.2.1 x
    have z := develop_base ha h.1 h.2.1 (develop a b x)
    rw [e,p] at z
    obtain ⟨y,hy,q⟩ := ih h.1 h.2.2.2 (neg_eq_zero.mp z.symm)
    exact ⟨y,hy,by rw [unfoldPoint,q,e]⟩

theorem turn (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    {r : ℚ} (hr : 1 ≤ r^2) :
    let b := fresh r a n
    let g := gap (through a b (1/2))
    dot b.1 b.1 = 1 ∧ a.1 ≠ -b.1 ∧ a.1 ≠ b.1 ∧ (1-g)/g ≤ 4 ∧
      dot b.1 a.1 = (r^2-1)/(r^2+1) ∧ dot b.1 n.1 = 2*r/(r^2+1) := by
  intro b g
  have e : dot b.1 a.1 = (r^2-1)/(r^2+1) := by
    rw [show b = fresh r a n from rfl,fresh,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,dot_add,
      dot_scale,dot_scale,ha,hp,mul_one,mul_zero,add_zero]
  have d : dot b.1 n.1 = 2*r/(r^2+1) := by
    rw [show b = fresh r a n from rfl,fresh,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,dot_add,
      dot_scale,dot_scale,dot_comm a.1,hn,hp,mul_one,mul_zero,zero_add]
  have u : dot b.1 b.1 = 1 := fresh_unit r ha hn hp
  have p : 0 < r^2+1 := by positivity
  have h : a.1 ≠ -b.1 := by
    intro t
    have e₀ : 0 ≤ dot b.1 a.1 := e.symm ▸ div_nonneg (sub_nonneg.mpr hr) p.le
    rw [t,show dot b.1 (-b.1) = -dot b.1 b.1 by simp [dot]; ring,u] at e₀
    norm_num at e₀
  have g₁ : 0 < g := (midpoint ha u h).1
  have g₂ : 4*(1-g) = 4/(r^2+1) := by
    rw [(pole_facts ha u).2.2.2,distSq,
      show a.1-b.1 = -(b.1-a.1) by abel,
      show dot (-(b.1-a.1)) (-(b.1-a.1)) = dot (b.1-a.1) (b.1-a.1) by simp [dot]; ring]
    exact fresh_dist r ha hn hp
  refine ⟨u,h,Ne.symm (fresh_ne r ha hn hp),?_,e,d⟩
  rw [div_le_iff₀ g₁]
  linarith only [g₂,(div_le_iff₀ p).mpr (show 4 ≤ 2*(r^2+1) by linarith)]

def next (ps : List Plane) (a n : Plane) (r : ℚ) :=
  fresh r (last ps a) (push ps a n)

theorem next_incidence (ps : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 ps a)
    (p : residual a x = 0) (q : residual n x = 0) (r : ℚ) :
    ∃ y, residual (last ps a) y = 0 ∧ residual (next ps a n r) y = 0 ∧ unfoldPoint ps a y = x := by
  obtain ⟨y,hy,e⟩ := fold_point ps ha h p
  refine ⟨y,hy,?_,e⟩
  rw [next,fresh,res_add,res_mul,res_mul,push_residual,e,q,hy]
  ring

theorem bends_one (ps : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 ps a)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) {r : ℚ} (hr : 1 ≤ r^2) :
    bends 4 (ps++[next ps a n r]) a := by
  induction ps generalizing a n with
  | nil =>
    obtain ⟨u,v,_,d,_⟩ := turn ha hn hp hr
    exact ⟨u,v,d,trivial⟩
  | cons b bs ih =>
    refine ⟨h.1,h.2.1,h.2.2.1,ih h.1 h.2.2.2 ?_ ?_⟩
    · rw [rotatePlane_tangent h.2.1 hp,rotate_inner (unit_ne ha) (sum_ne h.2.1),hn]
    · rw [rotatePlane_tangent h.2.1 hp]
      have rel := rotate_inner (unit_ne ha) (sum_ne h.2.1) n.1 a.1
      rwa [rotate_normal ha h.1 (sum_ne h.2.1),hp] at rel

theorem split_snoc {bs ps qs : List Plane} (h : bs++[b] = ps++a::qs) :
    (ps=bs ∧ a=b) ∨ ∃ l, bs=ps++a::l := by
  induction bs generalizing ps with
  | nil =>
    cases ps with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      exact Or.inl ⟨rfl,h.1.symm⟩
    | cons p ps => simp at h
  | cons w bs ih =>
    cases ps with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      exact Or.inr ⟨bs,by rw [h.1]; rfl⟩
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at h
      rcases ih h.2 with ⟨e,rfl⟩|⟨l,hl⟩
      · exact Or.inl ⟨by rw [e,h.1],rfl⟩
      · exact Or.inr ⟨l,by rw [hl,h.1]; rfl⟩

#print axioms next_incidence
#print axioms bends_one
end SaddleMount.Strip.Source
end
