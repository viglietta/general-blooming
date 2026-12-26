import EffectivePlaneChain
import ExplicitMotion

namespace SaddleMount.Develop
open ExplicitNormal EffectivePlane FreeNet.BitGrid
def Num (d : ℤ) (k : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, |a| ≤ 2^k ∧ (d:ℝ)*(x:ℝ) = a
def Den (k : ℕ) (d : ℤ) := d ≠ 0 ∧ |d| ≤ 2^k
def Box (d : ℤ) (k : ℕ) (x : V) := Num d k x.1 ∧ Num d k x.2.1 ∧ Num d k x.2.2
def Shared (k : ℕ) (x : V) := ∃ d, Den k d ∧ Box d k x

variable {k l m : ℕ} {a b d : ℤ} {x y : ℚ} {p q : V}
private theorem prod (h : |a| ≤ 2^k) (g : |b| ≤ 2^l) : |a*b| ≤ 2^(k+l) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul h g (abs_nonneg _) (by positivity)
private theorem inc (h : |a| ≤ 2^k) (g : k ≤ l) : |a| ≤ 2^l :=
  h.trans (pow_le_pow_right₀ (by decide) g)
theorem Den.mul (h : Den k a) (g : Den l b) : Den (k+l) (a*b) :=
  ⟨mul_ne_zero h.1 g.1,prod h.2 g.2⟩
theorem Den.mono (h : Den k d) (e : k ≤ l) : Den l d := ⟨h.1,inc h.2 e⟩
theorem Num.mono (h : Num d k x) (e : k ≤ l) : Num d l x := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨u,inc v e,w⟩
theorem Num.mul (h : Num a k x) (g : Num b l y) : Num (a*b) (k+l) (x*y) := by
  obtain ⟨u,r,s⟩ := h
  obtain ⟨v,t,w⟩ := g
  refine ⟨u*v,prod r t,?_⟩
  push_cast
  rw [←s,←w]
  ring
theorem Num.extend (h : Num a k x) (g : Den l b) : Num (a*b) (k+l) x := by
  have u : Num b l 1 := ⟨b,g.2,by simp⟩
  simpa using h.mul u
theorem Num.add (h : Num d k x) (g : Num d k y) : Num d (k+1) (x+y) := by
  obtain ⟨u,r,s⟩ := h
  obtain ⟨v,t,w⟩ := g
  refine ⟨u+v,?_,by push_cast; rw [mul_add,s,w]⟩
  rw [pow_succ,mul_two]
  exact (abs_add_le _ _).trans (add_le_add r t)
theorem Num.neg (h : Num d k x) : Num d k (-x) := by
  obtain ⟨u,r,s⟩ := h
  exact ⟨-u,by simpa using r,by simp [s]⟩
theorem Num.height (h : Num d k x) (g : Den k d) : Height k (x:ℝ) := by
  obtain ⟨u,r,s⟩ := h
  exact ⟨u,d,g.1,r,g.2,s⟩

theorem Box.mono (h : Box d k p) (e : k ≤ l) : Box d l p :=
  ⟨h.1.mono e,h.2.1.mono e,h.2.2.mono e⟩
theorem Box.extend (h : Box a k p) (g : Den l b) : Box (a*b) (k+l) p :=
  ⟨h.1.extend g,h.2.1.extend g,h.2.2.extend g⟩
theorem Box.add (h : Box d k p) (g : Box d k q) : Box d (k+1) (p+q) :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.add g.2.2⟩
theorem Box.neg (h : Box d k p) : Box d k (-p) :=
  ⟨h.1.neg,h.2.1.neg,h.2.2.neg⟩
theorem Box.inner (h : Box a k p) (g : Box b l q) : Num (a*b) (k+l+2) (dot p q) :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add ((h.2.2.mul g.2.2).mono (by omega))
theorem Box.smul (h : Box b l p) (g : Num a k x) : Box (a*b) (k+l) (x • p) :=
  ⟨g.mul h.1,g.mul h.2.1,g.mul h.2.2⟩

theorem start (h : Bound k p) : Shared (3*k) p := by
  obtain ⟨⟨x,a,ha,u,v,t⟩,⟨y,b,hb,w,r,s⟩,⟨z,c,hc,i,j,f⟩⟩ := h
  have da : Den k a := ⟨ha,v⟩
  have db : Den k b := ⟨hb,r⟩
  have dc : Den k c := ⟨hc,j⟩
  have nx : Num a k p.1 := ⟨x,u,t⟩
  have ny : Num b k p.2.1 := ⟨y,w,s⟩
  have nz : Num c k p.2.2 := ⟨z,i,f⟩
  rw [show 3*k = k+k+k by omega]
  refine ⟨_,(da.mul db).mul dc,(nx.extend db).extend dc,?_,?_⟩
  · rw [mul_comm a b]
    exact (ny.extend da).extend dc
  rw [mul_comm (a*b) c,add_assoc]
  exact nz.extend (da.mul db)

theorem Shared.bound (h : Shared k p) : Bound k p := by
  obtain ⟨d,g,x,y,z⟩ := h
  exact ⟨x.height g,y.height g,z.height g⟩
theorem Shared.mono (h : Shared k p) (e : k ≤ l) : Shared l p := by
  obtain ⟨d,g,u⟩ := h
  exact ⟨d,g.mono e,u.mono e⟩
theorem Shared.add (h : Shared k p) (g : Shared l q) : Shared (k+l+1) (p+q) := by
  obtain ⟨a,r,u⟩ := h
  obtain ⟨b,s,v⟩ := g
  refine ⟨a*b,(r.mul s).mono (by omega),(u.extend s).add ?_⟩
  rw [mul_comm,add_comm k]
  exact v.extend r
theorem Shared.neg (h : Shared k p) : Shared k (-p) := by
  obtain ⟨a,r,u⟩ := h
  exact ⟨a,r,u.neg⟩

theorem rankOne {r : V} (h : Shared k p) (g : Shared l q) (j : Shared m r) :
    Shared (k+l+2+m+1) (p - dot p q • r) := by
  obtain ⟨a,f,u⟩ := h
  obtain ⟨b,s,v⟩ := g
  obtain ⟨c,t,w⟩ := j
  rw [sub_eq_add_neg]
  exact ⟨a*b*c,((f.mul s).mul t).mono (by omega),
    (((u.extend s).extend t).mono (by omega)).add (w.smul (u.inner v)).neg⟩

theorem reflected (h : Shared k p) (g : Bound l q) : Shared (k+24*l+12) (reflect q p) := by
  have hh : Height (1+(3*(l+l)+2)) (((2:ℚ) / dot q q : ℚ) : ℝ) := by
    rw [Rat.cast_div,Rat.cast_ofNat]
    exact Height.two.div (g.inner g)
  have eq : reflect q p = p - dot p q • ((2 / dot q q : ℚ) • q) := by
    rw [reflect,smul_smul,div_eq_mul_inv,div_eq_mul_inv]
    congr 2
    ring
  rw [eq]
  exact (rankOne h (start g) (start (g.smul hh))).mono (by omega)

#print axioms reflected
end SaddleMount.Develop
