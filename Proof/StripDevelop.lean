import StripShell

noncomputable section
namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane
open EffectivePlane (residual)

def develop (a b : Plane) (x : R) : R :=
  let k := pole a b
  x - (2 * residual k x / (dot k.1 k.1:ℝ)) • lift k.1

theorem res_add (a b : Plane) (x : R) :
    residual (a+b) x = residual a x + residual b x := by
  simp [EffectivePlane.residual,inner,lift]
  ring

theorem res_sub (a b : Plane) (x : R) :
    residual (a-b) x = residual a x - residual b x := by
  simp [EffectivePlane.residual,inner,lift]
  ring

theorem res_mul (t : ℚ) (a : Plane) (x : R) :
    residual (t • a) x = t * residual a x := by
  simp [EffectivePlane.residual,inner,lift]
  ring

theorem res_pole (a b : Plane) (x : R) :
    residual (pole a b) x = (residual a x + residual b x)/2 := by
  rw [pole_eq,res_mul,res_add]
  push_cast
  ring

theorem res_develop (a b p : Plane) (x : R) :
    residual p (develop a b x) = residual (rotatePlane a b p) x := by
  have h (u : ℝ) (v : V) : residual p (x-u • lift v) =
      residual p x - u * (dot p.1 v:ℝ) := by
    rw [dot_comm,← lift_dot]
    simp [EffectivePlane.residual,inner]
    ring
  simp only [develop,rotatePlane,h,res_sub,res_mul]
  push_cast
  ring

theorem develop_fixes {a b : Plane} {x : R}
    (ha : residual a x = 0) (hb : residual b x = 0) : develop a b x = x := by
  simp [develop,res_pole,ha,hb]

variable {a b c n : Plane} {r : ℚ}

theorem develop_base (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (x : R) : residual a (develop a b x) = -residual b x := by
  have g := (midpoint ha hb ne).1
  have h : 2 * dot a.1 (pole a b).1 / dot (pole a b).1 (pole a b).1 = 2 := by
    rw [(pole_facts ha hb).1,(pole_facts ha hb).2.1,mul_div_cancel_right₀ _ g.ne']
  simp only [res_develop,rotatePlane,h,res_sub,res_mul,res_pole]
  push_cast
  ring

theorem develop_rigid (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (x y : R) : SaddleShell.sqDist (develop a b x) (develop a b y) = SaddleShell.sqDist x y := by
  let k := pole a b
  have g : 0 < (dot k.1 k.1:ℝ) := by
    exact_mod_cast positive (pole_ne ha hb ne)
  have eq (u v : R) : SaddleShell.sqDist u v = len (u-v) := by
    simp [SaddleShell.sqDist,len,inner,sq]
  have q (p n : R) (u : ℝ) :
      len (p-u • n) = len p - 2*u*inner p n + u^2*len n := by
    simp [len,inner]; ring
  have h : develop a b x - develop a b y =
      (x-y) - (2*inner (x-y) (lift k.1) / (dot k.1 k.1:ℝ)) • lift k.1 := by
    have t : inner (x-y) (lift k.1) = residual k x - residual k y := by
      simp [EffectivePlane.residual,inner]; ring
    rw [t,mul_sub,sub_div,sub_smul]
    simp only [develop,k]
    abel
  rw [eq,eq,h,q,lift_len]
  field_simp
  ring

theorem trace_step (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (ne : a.1 ≠ -b.1)
    (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1) {x : R} (hx : residual b x = 0) :
    residual (tangent b (child a b c)) x =
      residual (tangent a c) (develop a b x) -
      residual a x / (2 * (gap (through a b (1/2)):ℝ)) := by
  rw [tangent_child ha hb ne hc hca,res_add,res_develop,drift,res_sub,res_mul,
    res_pole,hx,(pole_facts ha hb).1]
  push_cast
  ring

def unfoldPoint : List Plane → Plane → R → R
  | [], _, x => x
  | b::bs, a, x => develop a b (unfoldPoint bs b x)

def travel (L : ℝ) : List Plane → Plane → R → Prop
  | [], _, _ => True
  | b::bs, a, x =>
    |residual a (unfoldPoint bs b x)| ≤ L ∧ travel L bs b x

theorem unfold_base (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    {x : R} (hx : residual (last bs a) x = 0) :
    residual a (unfoldPoint bs a x) = 0 := by
  induction bs generalizing a with
  | nil => exact hx
  | cons b bs ih =>
    rw [unfoldPoint,develop_base ha h.1 h.2.1,ih h.1 h.2.2.2 hx,neg_zero]

theorem trace_error (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hc : dot c.1 c.1 = 1) (hca : c.1 ≠ a.1)
    {L : ℝ} {x : R} (hx : residual (last bs a) x = 0) (t : travel L bs a x) :
    |residual (tangent (last bs a) (path bs a c)) x -
      residual (tangent a c) (unfoldPoint bs a x)| ≤ bs.length * (5*L/2) := by
  induction bs generalizing a c with
  | nil => simp [last,path,unfoldPoint]
  | cons b bs ih =>
    obtain ⟨hb,ne,u,v⟩ := h
    let y := unfoldPoint bs b x
    let d := child a b c
    have hy : residual b y = 0 := unfold_base bs hb v hx
    have h₁ := ih hb v (child_unit ha hb ne hc) (inversion ha hb ne hc hca).1 hx t.2
    have h₂ : |residual (tangent b d) y - residual (tangent a c) (develop a b y)| ≤ 5*L/2 := by
      have g := (midpoint ha hb ne).1
      have k : (1/5:ℚ) ≤ gap (through a b (1/2)) := by
        have e := (div_le_iff₀ g).mp u
        linarith
      have z : (1/5:ℝ) ≤ gap (through a b (1/2)) := by simpa using (Rat.cast_le (K:=ℝ) |>.mpr k)
      have p : 0 < 2*(gap (through a b (1/2)):ℝ) := by linarith
      have lo := (abs_nonneg _).trans t.1
      unfold d
      rw [trace_step ha hb ne hc hca hy,sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_div,abs_of_pos p,div_le_iff₀ p]
      exact t.1.trans (by linarith only [mul_le_mul_of_nonneg_left z lo])
    simp only [path,last,unfoldPoint,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem metric (p q : R) : SaddleShell.sqDist p q = len (p-q) := by
  simp [SaddleShell.sqDist,len,inner,sq]

theorem metric_add {p q x : R} {m D : ℝ} (hm : 0 < m)
    (h : SaddleShell.sqDist p q ≤ D^2) (g : SaddleShell.sqDist q x ≤ (m*D)^2) :
    SaddleShell.sqDist p x ≤ ((m+1)*D)^2 := by
  have u := nonneg (m • (p-q) - (q-x))
  have k : m * SaddleShell.sqDist p x + len (m • (p-q) - (q-x)) =
      (m+1)*m*SaddleShell.sqDist p q + (m+1)*SaddleShell.sqDist q x := by
    simp [SaddleShell.sqDist,len,inner]; ring
  apply le_of_mul_le_mul_left _ hm
  linarith only [k,u,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m+1)*m),
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ m+1)]

def linked (D : ℝ) : List Plane → Plane → R → R → Prop
  | [], _, p, x => SaddleShell.sqDist p x ≤ D^2
  | b::bs, a, p, x =>
    ∃ q : R, residual a q = 0 ∧ residual b q = 0 ∧
      SaddleShell.sqDist p q ≤ D^2 ∧ linked D bs b q x

theorem linked_bounds (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    {L D : ℝ} {p x : R} (t : linked D bs a p x) (pos : 0 ≤ D) (m : bs.length*D ≤ L) :
    SaddleShell.sqDist p (unfoldPoint bs a x) ≤ (((bs.length:ℝ)+1)*D)^2 ∧ travel L bs a x := by
  induction bs generalizing a p with
  | nil => simpa [unfoldPoint,travel,linked] using t
  | cons b bs ih =>
    obtain ⟨hb,ne,_,hbend⟩ := h
    obtain ⟨q,hq,hr,close,rest⟩ := t
    simp only [List.length_cons,Nat.cast_succ] at m ⊢
    obtain ⟨bound,g⟩ := ih hb hbend rest (by linarith)
    refine ⟨metric_add (m:=(bs.length:ℝ)+1) (by positivity) close ?_,?_,g⟩
    · rw [unfoldPoint,← develop_fixes hq hr,develop_rigid ha hb ne]
      exact bound
    · have u : len (lift a.1) = 1 := by rw [lift_len,ha,Rat.cast_one]
      have e (y : R) : residual a y = inner (q-y) (lift a.1) * (-1) := by
        simp [EffectivePlane.residual,inner] at hq ⊢
        linarith only [hq]
      apply le_trans _ m
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,e,mul_neg_one,neg_sq]
      rw [metric] at bound
      exact (cauchy u _).trans bound

theorem trace_corridor (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (hr : 2 ≤ r)
    {D : ℝ} {p x : R} (t : linked D bs a p x) (pos : 0 ≤ D) (hx : residual (last bs a) x = 0) :
    let c := path bs a (fresh r a n)
    |(2/(r:ℝ)) * residual (tangent (last bs a) c) x - residual n (unfoldPoint bs a x)| ≤
      5*(bs.length:ℝ)^2 * D / r := by
  have u := (linked_bounds bs ha h t pos le_rfl).2
  have k := trace_error bs ha h (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) hx u
  have z : (2:ℝ) ≤ r := by exact_mod_cast hr
  have v : (0:ℝ) < r := by linarith
  rw [fresh_tangent r ha hn hp,res_mul] at k
  push_cast at k
  intro c
  unfold c
  rw [div_mul_eq_mul_div,div_sub' v.ne',abs_div,abs_of_pos v,div_le_div_iff_of_pos_right v,
    abs_le]
  constructor <;> linarith only [abs_le.mp k]

theorem front_margin (bs : List Plane) (ha : dot a.1 a.1 = 1) (h : bends 4 bs a)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0) (hr : 2 ≤ r)
    {D : ℝ} {p x : R} (t : linked D bs a p x) (pos : 0 ≤ D) (hx : residual (last bs a) x = 0) :
    let c := path bs a (fresh r a n)
    let z := residual n (unfoldPoint bs a x)
    let ε := 5*(bs.length:ℝ)^2 * D / r
    (z < -ε → residual c x < 0) ∧ (residual c x ≤ 0 → z ≤ ε) ∧
      (residual c x = 0 → |z| ≤ ε) ∧ (ε < z → 0 < residual c x) := by
  intro c z ε
  have ne : c.1 ≠ (last bs a).1 :=
    (path_error bs ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) h).2.1
  have k := trace_corridor bs ha h hn hp hr t pos hx
  change |(2/(r:ℝ)) * residual (tangent (last bs a) c) x - z| ≤ ε at k
  rw [tangent_residual,hx,sub_zero,mul_zero,add_zero,← mul_assoc] at k
  let w := 2/(r:ℝ) * (distSq c.1 (last bs a).1:ℝ)⁻¹
  have wp : 0 < w := by
    have v : (2:ℝ) ≤ r := by exact_mod_cast hr
    have u : (0:ℝ) < r := by linarith
    have d : (0:ℝ) < distSq c.1 (last bs a).1 := by
      exact_mod_cast (show 0 < distSq c.1 (last bs a).1 from positive (sub_ne_zero.mpr ne))
    unfold w
    positivity
  change |w * residual c x - z| ≤ ε at k
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    apply neg_of_mul_neg_right _ wp.le
    linarith only [abs_le.mp k,e]
  · intro e
    linarith only [abs_le.mp k,mul_nonpos_of_nonneg_of_nonpos wp.le e]
  · intro e
    simpa [e] using k
  · intro e
    apply pos_of_mul_pos_right _ wp.le
    linarith only [abs_le.mp k,e]

#print axioms front_margin
#print axioms trace_corridor
#print axioms develop_rigid
#print axioms trace_error

end SaddleMount.Strip
end
