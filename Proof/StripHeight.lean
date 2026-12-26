import StripTransport

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane FreeNet.BitGrid

def Tiny (k : ℕ) (x : ℚ) : Prop := ∃ i : ℤ, |i| ≤ 2^k ∧ (i:ℚ) = x

def Triple (k : ℕ) (x : V) : Prop := Tiny k x.1 ∧ Tiny k x.2.1 ∧ Tiny k x.2.2

def Box (k : ℕ) (v : Column) : Prop := Triple k v.1 ∧ Tiny k v.2.1 ∧ Tiny k v.2.2

def Carry (k : ℕ) (c : Plane) : Prop := ∃ e : ℚ, e ≠ 0 ∧ Box k (e • col c)

variable {i j k : ℕ} {x y : ℚ}

theorem Tiny.neg (h : Tiny i x) : Tiny i (-x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨-a,by simpa,by simp⟩

theorem Tiny.mul (h : Tiny i x) (g : Tiny j y) : Tiny (i+j) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨a*b,?_,by simp⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem Tiny.add (h : Tiny i x) (g : Tiny i y) : Tiny (i+1) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨a+b,?_,by simp⟩
  rw [pow_succ,mul_two]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Tiny.mono (h : Tiny i x) (le : i ≤ j) : Tiny j x := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha.trans (pow_le_pow_right₀ (by decide) le),e⟩

theorem Tiny.two : Tiny 1 2 := ⟨2,by decide,by norm_num⟩

theorem Tiny.ratio (h : Tiny i x) (g : Tiny i y) (hy : y ≠ 0) :
    Height i ((y⁻¹*x:ℚ) : ℝ) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  have hb' : b ≠ 0 := by exact_mod_cast hy
  refine ⟨a,b,hb',ha,hb,?_⟩
  push_cast
  exact mul_inv_cancel_left₀ (by exact_mod_cast hb') _

theorem scaled {x : ℚ} (h : Height k (x:ℝ)) :
    ∃ q : ℚ, q ≠ 0 ∧ Tiny k q ∧ Tiny k (q*x) := by
  obtain ⟨a,b,hb,ha,hu,e⟩ := h
  exact ⟨b, by exact_mod_cast hb, ⟨b,hu,rfl⟩, ⟨a,ha,by exact_mod_cast e.symm⟩⟩

theorem carry {c : Plane} (h : planeBound k c) : Carry (4*k) c := by
  obtain ⟨x,hx,xs,xp⟩ := scaled h.1.1
  obtain ⟨y,hy,ys,yp⟩ := scaled h.1.2.1
  obtain ⟨z,hz,zs,zp⟩ := scaled h.1.2.2
  obtain ⟨w,hw,ws,wp⟩ := scaled h.2
  refine ⟨x*y*z*w, mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) hw, ?_⟩
  rw [show 4*k = k+k+k+k by omega]
  simp only [Box,Triple,col,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
  exact ⟨⟨by convert ((xp.mul ys).mul zs).mul ws using 1; ring,
          by convert ((xs.mul yp).mul zs).mul ws using 1; ring,
          by convert ((xs.mul ys).mul zp).mul ws using 1; ring⟩,
          by convert ((xs.mul ys).mul zs).mul wp using 1; ring,
          ((xs.mul ys).mul zs).mul ws⟩

theorem Carry.height {c : Plane} (h : Carry k c) : planeBound k c := by
  obtain ⟨e,he,h⟩ := h
  simp only [Box,Triple,col,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one] at h
  have f {a : ℚ} (ha : Tiny k (e*a)) : Height k (a:ℝ) := by
    simpa only [inv_mul_cancel_left₀ he] using ha.ratio h.2.2 he
  exact ⟨⟨f h.1.1, f h.1.2.1, f h.1.2.2⟩, f h.2.1⟩

theorem Triple.inner {u v : V} (h : Triple i u) (g : Triple j v) :
    Tiny (i+j+2) (dot u v) :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add ((h.2.2.mul g.2.2).mono (by omega))

variable {v w : Column}

theorem Box.pair_bound (h : Box i v) (g : Box j w) :
    Tiny (i+j+3) (pair v w) := by
  rw [pair,sub_eq_add_neg]
  exact (h.1.inner g.1).add ((h.2.2.mul g.2.2).neg.mono (by omega))

theorem Box.scale (h : Box i v) (g : Tiny j x) : Box (j+i) (x • v) :=
  ⟨⟨g.mul h.1.1,g.mul h.1.2.1,g.mul h.1.2.2⟩,g.mul h.2.1,g.mul h.2.2⟩

theorem Box.add (h : Box i v) (g : Box i w) : Box (i+1) (v+w) :=
  ⟨⟨h.1.1.add g.1.1,h.1.2.1.add g.1.2.1,h.1.2.2.add g.1.2.2⟩,
    h.2.1.add g.2.1,h.2.2.add g.2.2⟩

theorem Box.mono (h : Box i v) (le : i ≤ j) : Box j v :=
  ⟨⟨h.1.1.mono le,h.1.2.1.mono le,h.1.2.2.mono le⟩,h.2.1.mono le,h.2.2.mono le⟩

def applyCol (w v : Column) : Column :=
  pair w w • v + (2 * (-pair v w)) • w

theorem Box.applyCol_bound (h : Box i w) (g : Box j v) :
    Box (j+(2*i+5)) (applyCol w v) := by
  rw [show j+(2*i+5) = j+2*i+4+1 by omega]
  exact ((g.scale (h.pair_bound h)).mono (by omega)).add
    ((h.scale (Tiny.two.mul (g.pair_bound h).neg)).mono (by omega))

theorem applyCol_eq (z : Plane) (v : Column) (d e : ℚ) :
    applyCol (d • col z) (e • v) = (d^2*e) • update z v := by
  rw [applyCol,pair_left_smul,pair_symm (col z),pair_left_smul,pair_col,eval_self,
    pair_left_smul,pair_symm v,pair_left_smul,pair_symm (col z),pair_col,
    update,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

theorem Carry.step {c z : Plane} (g : Carry j c) (h : Carry i z) (hd : denom z c ≠ 0) :
    Carry (j+(2*i+5)) (move z c) := by
  obtain ⟨d,hd',h⟩ := h
  obtain ⟨e,he,g⟩ := g
  refine ⟨d^2*e*denom z c,mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd') he) hd,?_⟩
  have k₀ := h.applyCol_bound g
  rw [applyCol_eq] at k₀
  have hcol : col (move z c) = (denom z c)⁻¹ • update z (col c) := project hd
  rwa [hcol,smul_smul,mul_assoc,mul_inv_cancel₀ hd,mul_one]

def chain : List Plane → Plane → Plane
  | [], c => c
  | z::zs, c => chain zs (move z c)

theorem chain_carry (zs : List Plane) {c : Plane}
    (h : ∀ z ∈ zs, planeBound k z ∧ 0 < gap z)
    (g : Carry j c) (hc : dot c.1 c.1 = 1) :
    Carry (j+zs.length*(8*k+5)) (chain zs c) ∧
      dot (chain zs c).1 (chain zs c).1 = 1 := by
  induction zs generalizing c j with
  | nil => simpa [chain] using And.intro g hc
  | cons z zs ih =>
    have hz := h z (List.mem_cons_self ..)
    have hnext := g.step (carry hz.1) (denom_pos hz.2 hc).ne'
    have r := ih (fun a t => h a (List.mem_cons_of_mem z t)) hnext (move_unit hz.2 hc)
    rw [chain,List.length_cons,Nat.succ_mul]
    rw [show j+(2*(4*k)+5)+zs.length*(8*k+5) = j+(zs.length*(8*k+5)+(8*k+5)) by omega] at r
    exact r

theorem chain_height (zs : List Plane) {c : Plane}
    (h : ∀ z ∈ zs, planeBound k z ∧ 0 < gap z)
    (g : planeBound j c) (hc : dot c.1 c.1 = 1) :
    planeBound (4*j+zs.length*(8*k+5)) (chain zs c) :=
  (chain_carry zs h (carry g) hc).1.height

theorem through_height {a b : Plane} {t : ℚ} (ha : planeBound k a) (hb : planeBound k b)
    (ht : Height i (t:ℝ)) : planeBound (i+(k+k+1)) (through a b t) := by
  refine ⟨(ha.1.sub hb.1).smul ht,?_⟩
  simp only [through,Prod.smul_snd,Prod.snd_sub,smul_eq_mul,Rat.cast_mul,Rat.cast_sub]
  exact ht.mul (ha.2.sub hb.2)

#print axioms applyCol_eq
#print axioms chain_height
#print axioms through_height

end SaddleMount.Strip
