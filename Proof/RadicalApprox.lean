import RadicalScale
import QuantBisection

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

def Approx (s : X → Word) (f : X → ℝ) :=
  ∀ {n : X → ℕ}, Tally s n → ∃ a : X → ℚ, Q s a ∧ ∀ i, |(a i:ℝ) - f i| ≤ step (n i)

theorem halve (k : ℕ) : step (k+1) = step k / 2 := by
  rw [step_split]
  norm_num [step]
  ring

theorem rescale (k m : ℕ) : step (k+m) * 2^m = step k := by
  rw [step_split,mul_assoc,step,step,one_div_mul_cancel (by positivity),mul_one]

theorem product_error {a b x y : ℝ} {p q k : ℕ}
    (u : |a-x| ≤ step (k+2+q)) (v : |b-y| ≤ step (k+2+p))
    (w : |x| ≤ 2^p) (z : |y| ≤ 2^q) : |a*b-x*y| ≤ step k := by
  have r : |b| ≤ 2 * 2^q := by
    have t := one_le_pow₀ (n:=q) (by norm_num : (1:ℝ) ≤ 2)
    have e := abs_add_le (b-y) y
    rw [sub_add_cancel] at e
    linarith only [t,e,z,v,step_small (k+2+p)]
  have e := mul_le_mul u r (abs_nonneg _) (step_pos _).le
  rw [←mul_assoc, mul_right_comm _ 2, rescale] at e
  have j := mul_le_mul v w (abs_nonneg _) (step_pos _).le
  rw [rescale] at j
  rw [show a*b-x*y = (a-x)*b + (b-y)*x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  rw [show k+2=k+1+1 by rfl,halve,halve] at e j
  linarith only [e,j,step_pos k]

namespace Approx

theorem exactQ {a : X → ℚ} (h : Q s a) : Approx s (fun i => (a i:ℝ)) :=
  fun {_} _ => ⟨a,h,fun i => by simp only [sub_self,abs_zero];exact (step_pos _).le⟩

theorem add (u : Approx s f) (v : Approx s g) : Approx s (fun i => f i+g i) := by
  intro n k
  obtain ⟨a,p,r⟩ := u (k.add (Tally.const s 1))
  obtain ⟨b,q,w⟩ := v (k.add (Tally.const s 1))
  refine ⟨_,p.add q,fun i => ?_⟩
  rw [Rat.cast_add,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  exact (add_le_add (r i) (w i)).trans (by rw [halve,add_halves])

theorem neg (u : Approx s f) : Approx s (fun i => -f i) := by
  intro n k
  obtain ⟨a,p,r⟩ := u k
  exact ⟨_,p.neg,fun i => by rw [Rat.cast_neg,neg_sub_neg,abs_sub_comm]; exact r i⟩

theorem mul (u : Approx s f) (v : Approx s g) (h : Bounded s f) (t : Bounded s g) :
    Approx s (fun i => f i*g i) := by
  intro n k
  obtain ⟨P,j,z⟩ := h
  obtain ⟨Q,m,d⟩ := t
  obtain ⟨a,p,r⟩ := u ((k.add (Tally.const s 2)).add m)
  obtain ⟨b,q,w⟩ := v ((k.add (Tally.const s 2)).add j)
  exact ⟨_,p.mul q,fun i => by rw [Rat.cast_mul]; exact product_error (r i) (w i) (z i) (d i)⟩

end Approx
#print axioms Approx.mul
end PairedInteger.Radical
end
