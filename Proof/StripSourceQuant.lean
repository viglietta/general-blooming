import StripSourceRouteTime
import StripSourceCrease
import QuantUnit

namespace SaddleMount.Strip.Source
open ExplicitNormal EffectivePlane TrianglePair.Approx.Quant
open FreeNet.BitGrid (Height)

def recordOffset (p : Plane) (K k : ℕ) :=
  (2:ℚ)^K * component p.2 (dot p.1 p.1 * ((2:ℚ)^K)^2) (k+K)

def rootPlane (p : Plane) (k : ℕ) : Plane :=
  let b := normalBits k+4
  (free (quantize p.1 (b+4)),recordOffset p k b)

def tangentPlane (a p : Plane) (k : ℕ) : Plane :=
  let b := normalBits k
  (transmit (U a) a.1 (quantize p.1 (b+4)),recordOffset p (k+4) b)

variable {p a : Plane} {K k B : ℕ} {s t : ℝ}

theorem offset_height (p : Plane) (K k : ℕ) :
    Height (K+(k+K)) (recordOffset p K k:ℝ) := by
  rw [recordOffset,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact ((Height.two.pow K).mul (component_small _ _ _)).mono (by omega)

theorem offset_accurate (h : len (s • lift p.1) = 1) (hs : 0 ≤ s) (hv : |s*(p.2:ℝ)| ≤ 2^K)
    (k : ℕ) : |(recordOffset p K k:ℝ)-s*(p.2:ℝ)| ≤ step k := by
  have t : 0 < (2:ℝ)^K := by positivity
  rw [len_smul,lift_len] at h
  have r : (s/2^K)^2 * ((dot p.1 p.1 * ((2:ℚ)^K)^2:ℚ):ℝ) = 1 := by
    push_cast
    rw [div_pow]
    field_simp
    exact h
  have v : (s/2^K * (p.2:ℝ))^2 ≤ 1 := by
    rw [div_mul_eq_mul_div]
    have e := (div_le_one t).mpr hv
    rw [←abs_of_pos t,←abs_div] at e
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) e 2
  have e := component_error (k+K) (div_nonneg hs t.le) r v
  have b : |(component p.2 (dot p.1 p.1 * ((2:ℚ)^K)^2) (k+K):ℝ)-s/2^K*(p.2:ℝ)| ≤ step (k+K) := (sq_le_sq₀ (abs_nonneg _) (step_pos (k+K)).le).mp (by rw [sq_abs]; exact e)
  rw [recordOffset,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  have eq (x : ℝ) : 2^K*x - s*(p.2:ℝ) = 2^K*(x-s/2^K*(p.2:ℝ)) := by
    field_simp
  rw [eq,abs_mul,abs_of_pos t]
  apply (mul_le_mul_of_nonneg_left b t.le).trans_eq
  rw [step,pow_add,step]
  field_simp

theorem root_spec (s : ℝ) (t : ℝ) (ht : 0 ≤ t) (p : Plane) (k : ℕ)
    (unit : t • lift p.1 = support s) (offset : t*(p.2:ℝ) = supportOffset s)
    (bound : |supportOffset s| ≤ 2^k) : ApproxRoot s k (rootBits k) (rootPlane p k) := by
  let b := normalBits k+4
  have h : len (t • lift p.1) = 1 := by rw [unit,support_unit]
  have eq := quantize_error (b+4) ht h
  have g := guard_bits b
  have v := free_error h eq (by linarith only [g.1,sq_nonneg (step (b+4))])
  rw [unit] at v
  refine ⟨v.1,⟨?_,?_⟩,?_,?_⟩
  · exact ((quantize_small p.1 (b+4)).free).mono (by unfold rootBits b; omega)
  · exact (offset_height p k b).mono (by unfold rootBits b normalBits; omega)
  · change err (lift (free (quantize p.1 (b+4)))) (support s) ≤ step b^2
    linarith only [v.2,g.2,sq_nonneg (step (b+4))]
  · rw [←offset] at bound ⊢
    exact offset_accurate h ht bound _

theorem tangent_spec (r : ApproxRoot s k B a) (t : ℝ) (ht : 0 ≤ t) (p : Plane)
    (unit : len (t • lift p.1) = 1) (perp : inner (support s) (t • lift p.1) = 0)
    (bound : |t*(p.2:ℝ)| ≤ 2^(k+4)) :
    let n := tangentPlane a p k
    dot n.1 n.1 = 1 ∧ dot n.1 a.1 = 0 ∧
      close (step (normalBits k)) (lift n.1) (t • lift p.1) ∧
      |(n.2:ℝ)-t*(p.2:ℝ)| ≤ step (normalBits k) ∧ planeBound (stripBits B k) n := by
  let b := normalBits k
  have ex := quantize_error (b+4) ht unit
  have g := guard_bits b
  have ax := Strip.axis r.1
  have rel : err (lift a.1) (support s) ≤ step (b+4)^2 * len (lift a.1) := by
    rw [lift_len,r.1,Rat.cast_one,mul_one]
    exact r.2.2.1
  have q := transmitted_error ax.1 (unit_ne r.1) ((dot_comm _ _).trans ax.2.2.2.1)
    unit perp rel ex (by linarith only [g.1])
  refine ⟨q.1,(dot_comm _ _).trans q.2.1,?_,offset_accurate unit ht bound b,?_,?_⟩
  · apply err_close (step_pos b).le
    exact q.2.2.trans (by linarith only [g.2])
  · exact ((axis_bound a r.2.1.1).mono (show 10*B+20 ≤ 10*B+20+normalBits k+4 by omega)).transmit
      (r.2.1.1.mono (by omega)) ((quantize_small p.1 (b+4)).mono (by unfold b; omega))
  · exact (offset_height p (k+4) b).mono (by unfold stripBits b normalBits; omega)

#print axioms root_spec
#print axioms tangent_spec
end SaddleMount.Strip.Source

namespace PairedInteger
open Complexity SaddleMount ExplicitNormal EffectivePlane Strip Strip.Source

variable {X : Type} {s : X → Word} {K k : X → ℕ} {p a : X → Plane}

theorem Tally.normalBits (h : Tally s k) : Tally s (fun x => Source.normalBits (k x)) :=
  ((Tally.const s 2).mul h).add (Tally.const s 12)

theorem PlaneQ.recordOffset (f : PlaneQ s p) (u : Tally s K) (h : Tally s k) :
    Q s (fun x => Source.recordOffset (p x) (K x) (k x)) :=
  u.binaryPower.mul (f.height.component
    ((f.normal.dot f.normal).mul (u.binaryPower.pow 2)) (h.add u))

theorem PlaneQ.rootPlane (f : PlaneQ s p) (h : Tally s k) :
    PlaneQ s (fun x => Source.rootPlane (p x) (k x)) :=
  let b := h.normalBits.add (Tally.const s 4)
  PlaneQ.mk (f.normal.quantize (b.add (Tally.const s 4))).free (f.recordOffset h b)

theorem PlaneQ.tangentPlane (f : PlaneQ s a) (g : PlaneQ s p) (h : Tally s k) :
    PlaneQ s (fun x => Source.tangentPlane (a x) (p x) (k x)) :=
  let b := h.normalBits
  let z := (f.normal.sub (VecQ.const s vertical)).reflect (VecQ.const s (1,0,0))
  PlaneQ.mk (z.transmit f.normal (g.normal.quantize (b.add (Tally.const s 4))))
    (g.recordOffset (h.add (Tally.const s 4)) b)

#print axioms PlaneQ.tangentPlane
end PairedInteger
