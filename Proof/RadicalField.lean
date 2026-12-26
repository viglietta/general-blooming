import RadicalBound

noncomputable section
namespace PairedInteger.Radical
open Complexity ConvexUnfolding
open scoped Classical
variable {X : Type} {s : X → Word} {t f g : X → ℝ}

theorem conjugate (a b y : ℝ) :
    let d := a*a - b*b*(y*y)
    (a+b*y)⁻¹ = (if d = 0 then if a+b*y = 0 then 0 else (a+a)⁻¹ else a*d⁻¹)
      + (if d = 0 then 0 else (-b)*d⁻¹)*y := by
  intro d
  have e : (a+b*y)*(a-b*y) = d := by unfold d; ring
  by_cases h : d = 0
  · rw [ite_eq_left h,ite_eq_left h,zero_mul,add_zero]
    by_cases p : a+b*y = 0
    · rw [ite_eq_left p,p,inv_zero]
    have q := (mul_eq_zero.mp (e.trans h)).resolve_left p
    rw [ite_eq_right p,sub_eq_zero.mp q]
  rw [ite_eq_right h,ite_eq_right h]
  apply inv_eq_of_mul_eq_one_right
  calc
    _ = ((a+b*y)*(a-b*y))*d⁻¹ := by ring
    _ = 1 := by rw [e,mul_inv_cancel₀ h]

namespace Field
variable (F : Field s)
def Adj (t : X → ℝ) (f : X → ℝ) : Prop :=
  ∃ a b : X → ℝ, F.mem a ∧ F.mem b ∧ ∀ i, f i = a i + b i * Real.sqrt (t i)

theorem old (t : X → ℝ) (e : F.mem f) : F.Adj t f :=
  ⟨f,_,e,F.zero,fun i => by simp⟩

theorem generator (t : X → ℝ) : F.Adj t (fun i => Real.sqrt (t i)) :=
  ⟨_,_,F.zero,F.one,by simp⟩

theorem square (h : F.mem t) : F.mem (fun i => Real.sqrt (t i)*Real.sqrt (t i)) := by
  apply F.extend (F.cut (fun i => 0 ≤ t i) h F.zero)
  intro i
  split
  · exact (Real.mul_self_sqrt ‹_›).symm
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ‹_›),zero_mul]

theorem invert (h : F.mem t) (p : F.Adj t f) :
    F.Adj t (fun i => (f i)⁻¹) := by
  obtain ⟨a,b,u,v,w⟩ := p
  let d := fun i => a i*a i-b i*b i*(Real.sqrt (t i)*Real.sqrt (t i))
  have k : F.mem d := F.sub (F.mul u u) (F.mul (F.mul v v) (F.square h))
  let cond := fun i => d i = 0
  let z := fun i => a i+b i*Real.sqrt (t i) = 0
  refine ⟨_,_,F.cut cond (F.cut z F.zero (F.inv (F.add u u))) (F.mul u (F.inv k)),
    F.cut cond F.zero (F.mul (F.neg v) (F.inv k)),fun i => ?_⟩
  dsimp only
  rw [w]
  exact conjugate _ _ _

def adjoin (h : F.mem t) : Field s where
  mem := F.Adj t
  rational p := F.old t (F.rational p)
  bound := by
    rintro f ⟨a,b,u,v,r⟩
    have p := (F.bound u).add ((F.bound v).mul (F.bound h).root)
    exact (funext r).symm ▸ p
  add := by
    rintro f g ⟨a,b,u,v,r⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.add u w,F.add v z,fun i => ?_⟩
    dsimp only
    rw [r,p]
    ring
  mul := by
    rintro f g ⟨a,b,u,v,r⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.add (F.mul u w) (F.mul (F.mul v z) (F.square h)),
      F.add (F.mul u z) (F.mul v w),fun i => ?_⟩
    dsimp only
    rw [r,p]
    ring
  inv := F.invert h
  cut := by
    rintro P f g ⟨a,b,u,v,r⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.cut P u w,F.cut P v z,fun i => ?_⟩
    by_cases k : P i
    · simpa only [ite_eq_left k] using r i
    · simpa only [ite_eq_right k] using p i

end Field
#print axioms Field.adjoin
end PairedInteger.Radical
end
