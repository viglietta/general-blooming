import BitThickBudget
import PolygonOrthoScaleDyadic
import PolygonOffsets

noncomputable section
namespace FreeNet.Physical
open BitGrid Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps
open _root_.Bridge.Controller (field value length_field value_field)

abbrev Op := Bool × Bool × Bool

def applyOp (x y : ℝ) : Op → ℝ
  | (false,false,false) => x+y
  | (false,false,true) => x-y
  | (false,true,false) => x*y
  | (false,true,true) => x/y
  | (true,false,false) => Real.sqrt x
  | (true,false,true) => -x
  | (true,true,false) => x^2
  | (true,true,true) => x^10

inductive Formula
  | literal (negative : Bool) (numerator denominator : Word)
  | node (op : Op) (left right : Formula)

namespace Formula

def eval : Formula → ℝ
  | .literal s p q => (if s then -(value p:ℝ) else (value p:ℝ)) / (value q:ℝ)
  | .node o a b => applyOp a.eval b.eval o

def depth : Formula → ℕ
  | .literal _ _ _ => 0
  | .node _ a b => max a.depth b.depth + 1

def code : Formula → Word
  | .literal s p q => false :: s :: pairWords p q
  | .node o a b => true :: o.1 :: o.2.1 :: o.2.2 :: pairWords a.code b.code

theorem pair_inj {a b c d : Word} (e : pairWords a b = pairWords c d) :
    a = c ∧ b = d := by
  have x := congrArg firstWord e
  have y := congrArg secondWord e
  rw [firstWord_pair,firstWord_pair] at x
  rw [secondWord_pair,secondWord_pair] at y
  exact ⟨x,y⟩

theorem injective : Function.Injective code := by
  intro a
  induction a with
  | literal s p q =>
    rintro (⟨s',p',q'⟩|⟨o,a,b⟩) e
    · obtain ⟨rfl,h⟩ : s = s' ∧ pairWords p q = pairWords p' q' := by simpa [code] using e
      obtain ⟨rfl,rfl⟩ := pair_inj h
      rfl
    · simp [code] at e
  | node o a b ha hb =>
    rintro (⟨s',p',q'⟩|⟨o',a',b'⟩) e
    · simp [code] at e
    · simp only [code,List.cons.injEq,true_and] at e
      have h : o = o' := Prod.ext e.1 (Prod.ext e.2.1 e.2.2.1)
      obtain ⟨u,v⟩ := pair_inj e.2.2.2
      rw [h,ha u,hb v]

end Formula

def width (t : ℕ) := coordCost t + (7+exponent t*4) + 20
def budget (t d : ℕ) := (4*width t+12)*4^d

def Enc (t d : ℕ) (x : ℝ) :=
  ∃ f : Formula, f.eval = x ∧ f.depth ≤ d ∧ f.code.length ≤ budget t d

namespace Enc
variable {t d m n : ℕ} {x y : ℝ}

theorem lit_aux {b : ℕ} (h : Height b x) :
    ∃ f : Formula, f.eval = x ∧ f.depth ≤ 0 ∧ f.code.length ≤ 4*b+12 := by
  obtain ⟨p,q,hq,hp,hu,eq⟩ := h.positive
  have key {z : ℕ} (hz : z ≤ 2^b) : value (field (b+1) z) = z :=
    value_field _ _ (hz.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have p' : p.natAbs ≤ 2^b := by exact_mod_cast (show (p.natAbs:ℤ) ≤ 2^b by simpa using hp)
  have q' : q.natAbs ≤ 2^b := by
    exact_mod_cast (show (q.natAbs:ℤ) ≤ 2^b by simpa [abs_of_pos hq] using hu)
  refine ⟨.literal (decide (p<0)) (field (b+1) p.natAbs) (field (b+1) q.natAbs),?_,le_rfl,?_⟩
  · rw [Formula.eval,key p',key q']
    have a : (q.natAbs:ℝ) = q := by simp [abs_of_pos hq]
    have u : (if decide (p < 0) then -(p.natAbs:ℝ) else (p.natAbs:ℝ)) = p := by
      by_cases d : p < 0
      · simp [d,abs_of_neg d]
      · simp [d,abs_of_nonneg (le_of_not_gt d)]
    rw [u,a,← eq,mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne')]
  · simp only [Formula.code,List.length_cons,pairWords_length,length_field]
    omega

theorem literal (h : Height (width t) x) : Enc t 0 x := by
  obtain ⟨f,e,k,l⟩ := lit_aux h
  exact ⟨f,e,k,by simpa [budget] using l⟩

theorem mono (h : Enc t m x) (l : m ≤ n) : Enc t n x := by
  obtain ⟨f,hf,k,b⟩ := h
  exact ⟨f,hf,k.trans l,b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))⟩

theorem node (o : Op) (a : Enc t m x) (b : Enc t n y) :
    Enc t (max m n+1) (applyOp x y o) := by
  obtain ⟨p,rfl,dp,hp⟩ := a.mono (le_max_left m n)
  obtain ⟨q,rfl,dq,hq⟩ := b.mono (le_max_right m n)
  refine ⟨.node o p q,rfl,Nat.succ_le_succ (max_le dp dq),?_⟩
  rw [show budget t (max m n+1) = budget t (max m n)*4 by unfold budget; rw [pow_succ,mul_assoc]]
  have l : 12 ≤ budget t (max m n) := le_trans (by omega : 12 ≤ 4*width t+12)
    (Nat.le_mul_of_pos_right _ (by positivity))
  simp only [Formula.code,List.length_cons,pairWords_length]
  omega

theorem add (a : Enc t m x) (b : Enc t n y) : Enc t (max m n+1) (x+y) :=
  node (false,false,false) a b
theorem sub (a : Enc t m x) (b : Enc t n y) : Enc t (max m n+1) (x-y) :=
  node (false,false,true) a b
theorem mul (a : Enc t m x) (b : Enc t n y) : Enc t (max m n+1) (x*y) :=
  node (false,true,false) a b
theorem div (a : Enc t m x) (b : Enc t n y) : Enc t (max m n+1) (x/y) :=
  node (false,true,true) a b
theorem sqrt (a : Enc t d x) : Enc t (d+1) (Real.sqrt x) :=
  (node (true,false,false) a a).mono (by omega)
theorem neg (a : Enc t d x) : Enc t (d+1) (-x) :=
  (node (true,false,true) a a).mono (by omega)
theorem sq (a : Enc t d x) : Enc t (d+1) (x^2) :=
  (node (true,true,false) a a).mono (by omega)
theorem ten (a : Enc t d x) : Enc t (d+1) (x^10) :=
  (node (true,true,true) a a).mono (by omega)
theorem abs (a : Enc t d x) : Enc t (d+1) |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact a.mono (by omega)
  · rw [abs_of_nonpos h]; exact a.neg

theorem zero (t : ℕ) : Enc t 0 0 := literal (Height.zero.mono (Nat.zero_le _))
theorem one (t : ℕ) : Enc t 0 1 := literal (Height.one.mono (Nat.zero_le _))
theorem margin_enc (t : ℕ) : Enc t 0 (margin t) :=
  literal ((margin_bits t).mono (by unfold width; omega))

end Enc

theorem width_poly : PolynomialBound width := by
  have c := PolynomialBound.constant
  have line := ((c 150).mul max_poly).add (c 60)
  have pt := ((c 6).mul line).add (c 3)
  have coord := (((c 2000).mul max_poly).add ((c 20).mul pt)).add (c 500)
  exact (coord.add ((c 7).add (exponent_poly.mul (c 4)))).add (c 20)

theorem budget_poly (d : ℕ) : PolynomialBound (fun t => budget t d) :=
  (((PolynomialBound.constant 4).mul width_poly).add (PolynomialBound.constant 12)).mul
    (PolynomialBound.constant (4^d))

#print axioms FreeNet.Physical.Formula.injective
#print axioms FreeNet.Physical.Enc.literal
#print axioms FreeNet.Physical.budget_poly
end FreeNet.Physical
