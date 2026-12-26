import TerminalTime

namespace SaddleMount.Strip.Terminal
open ExplicitNormal EffectivePlane PairedInteger

def direction (b : Plane) (x : V) := x - dot x b.1 • b.1
def fraction (a b n : Plane) (x : V) :=
  dot (direction b x) n.1 / dot (direction b x) a.1
def extra (t : ℚ) (k : ℕ) := k + (qcode (1/t)).length
def attach (a b c : Plane) (x : V) (t : ℚ) (k : ℕ) :=
  bend a b c (fraction a b c x) (extra t k)

variable {a b c n : Plane} {x : V} {u t : ℚ}

theorem perpendicular (hb : dot b.1 b.1 = 1) (x : V) :
    dot (direction b x) b.1 = 0 := by
  rw [direction,dot_sub,dot_scale,hb,mul_one,sub_self]

theorem aligned (hb : dot b.1 b.1 = 1) (f : dot (direction b x) a.1 ≠ 0) (n : Plane) :
    dot (direction b x) (n - fraction a b n x • (a-b)).1 = 0 := by
  rw [Prod.fst_sub,Prod.smul_fst,Prod.fst_sub,dot_comm,dot_sub,dot_scale,dot_sub,
    dot_comm b.1,perpendicular hb,dot_comm n.1,dot_comm a.1,fraction,sub_zero,
    div_mul_cancel₀ _ f,sub_self]

theorem slope_read (f : dot (direction b x) a.1 ≠ 0) (n : Plane) (u t : ℚ) :
    fraction a b (u • a + t • n) x = u + t * fraction a b n x := by
  unfold fraction
  rw [Prod.fst_add,Prod.smul_fst,Prod.smul_fst,dot_comm,dot_add,dot_scale,dot_scale,
    dot_comm a.1,dot_comm n.1]
  field_simp

theorem margin_extra (ht : 0 < t) (k : ℕ) :
    (1:ℚ) / 2^(extra t k) ≤ (1/2^k)*t := by
  have h := length_cap (1/t)
  rw [div_le_iff₀ ht] at h
  rw [extra,pow_add,div_le_iff₀ (by positivity)]
  exact h.trans (le_of_eq (by field_simp))

theorem adjust (a b n : Plane) (u t v : ℚ) (ht : 0 < t) :
    (u • a + t • n) - v • (a-b) = u • b + t • (n - ((v-u)/t) • (a-b)) := by
  rw [smul_sub t,smul_smul,mul_div_cancel₀ _ ht.ne',sub_smul,smul_sub u a b]
  abel

theorem connection (h : dot c.1 c.1 = 1) (d : det a b c ≠ 0)
    (ht : 0 < t) (e : c = u • a + t • n)
    (f : dot (direction b x) a.1 ≠ 0) (p : 0 < u+t*fraction a b n x) (k : ℕ) :
    let z := attach a b c x t k
    dot z.1 z.1 = 1 ∧ det a b z ≠ 0 ∧ det a c z ≠ 0 ∧ det b c z ≠ 0 ∧
    meet a b z = meet a b c ∧ (∀ s : ℚ, rear a b z s = rear a b c s) ∧
    ∃ y r : ℚ, 0 < y ∧ 0 < u+t*r ∧ r ≤ fraction a b n x ∧
      fraction a b n x - r ≤ 1/2^k ∧ z = y • (u • b + t • (n - r • (a-b))) := by
  have eq : fraction a b c x = u+t*fraction a b n x := by rw [e,slope_read f]
  obtain ⟨i,j,m,o,w,s,y,v,hy,hv,q,g,z⟩ :=
    terminal h d (show 0 < fraction a b c x by rwa [eq]) (extra t k)
  rw [eq] at q g
  refine ⟨i,j,m,o,w,s,y,(v-u)/t,hy,?_,?_,?_,z.trans ?_⟩
  · rwa [mul_div_cancel₀ _ ht.ne',add_sub_cancel]
  · rw [div_le_iff₀ ht]; linarith only [q]
  · rw [sub_le_comm,le_div_iff₀ ht]
    have e' := g.trans (margin_extra ht k)
    linarith only [e']
  · rw [e,adjust a b n u t v ht]

theorem projection_error (hb : dot b.1 b.1 = 1) (f : dot (direction b x) a.1 ≠ 0)
    (n : Plane) (r : ℚ) :
    dot (direction b x) (n - r • (a-b)).1 =
      (fraction a b n x - r) * dot (direction b x) a.1 := by
  rw [Prod.fst_sub,Prod.smul_fst,Prod.fst_sub,dot_comm,dot_sub,dot_scale,dot_sub,
    dot_comm b.1,perpendicular hb,dot_comm n.1,dot_comm a.1,fraction,sub_zero,sub_mul,
    div_mul_cancel₀ _ f]

theorem fresh_read {r : ℚ} (hr : 2 ≤ r) :
    let u := (r^2-1)/(r^2+1)
    let t := 2*r/(r^2+1)
    1/2 ≤ u ∧ 0 < t ∧ fresh r a n = u • a + t • n := by
  have z : 0 < r := by linarith only [hr]
  refine ⟨?_,by positivity,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hr]

#print axioms connection
end SaddleMount.Strip.Terminal

namespace PairedInteger
open Complexity SaddleMount ExplicitNormal EffectivePlane Strip.Terminal
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {a b c : X → Plane} {x : X → V} {t : X → ℚ} {k : X → ℕ}

theorem PlaneQ.attach (A : PlaneQ s a) (B : PlaneQ s b) (C : PlaneQ s c)
    (w : VecQ s x) (u : Q s t) (l : Tally s k) :
    PlaneQ s (fun i => attach (a i) (b i) (c i) (x i) (t i) (k i)) := by
  have z := w.sub (B.normal.smul (w.dot B.normal))
  exact A.turn B C ((z.dot C.normal).div (z.dot A.normal))
    (l.add (Tally.length ((Q.const s 1).div u)))

#print axioms PlaneQ.attach
end PairedInteger
