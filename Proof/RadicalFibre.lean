import RadicalFamily

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}


namespace Family
variable (F : Family s)

def Adj (t : X → ℝ) (f : ∀ x, J x → ℝ) : Prop :=
  ∃ a b : ∀ x, J x → ℝ, F.row a ∧ F.row b ∧ ∀ x i, f x i = a x i + b x i * Real.sqrt (t x)

theorem old (t : X → ℝ) (e : F.row a) : F.Adj t a :=
  ⟨a,_,e,F.zero,fun x i => by simp⟩

theorem invert (h : F.core.mem r) (p : F.Adj r a) :
    F.Adj r (fun x i => (a x i)⁻¹) := by
  obtain ⟨a,b,u,v,w⟩ := p
  let d := fun x i => a x i*a x i-b x i*b x i*(Real.sqrt (r x)*Real.sqrt (r x))
  have k : F.row d := F.sub (F.mul u u) (F.mul (F.mul v v) (F.const (F.core.square h)))
  let cond := fun x i => d x i = 0
  let z := fun x i => a x i+b x i*Real.sqrt (r x) = 0
  refine ⟨_,_,F.cut cond (F.cut z F.zero (F.inv (F.add u u))) (F.mul u (F.inv k)),
    F.cut cond F.zero (F.mul (F.neg v) (F.inv k)),fun x i => ?_⟩
  dsimp only
  rw [w]
  exact conjugate _ _ _

def adjoin (h : F.core.mem r) : Family s where
  core := F.core.adjoin h
  row := F.Adj r
  rat := fun p e => F.old r (F.rat p e)
  const := by
    rintro J t ⟨a,b,u,v,w⟩
    exact ⟨_,_,F.const u,F.const v,fun x _ => w x⟩
  add := by
    rintro J f g ⟨a,b,u,v,t⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.add u w,F.add v z,fun x i => ?_⟩
    dsimp only
    rw [t,p]
    ring
  mul := by
    rintro J f g ⟨a,b,u,v,t⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.add (F.mul u w) (F.mul (F.mul v z) (F.const (F.core.square h))),
      F.add (F.mul u z) (F.mul v w),fun x i => ?_⟩
    dsimp only
    rw [t,p]
    ring
  inv := F.invert h
  cut := by
    rintro J P f g ⟨a,b,u,v,t⟩ ⟨c,d,w,z,p⟩
    refine ⟨_,_,F.cut P u w,F.cut P v z,fun x i => ?_⟩
    by_cases k : P x i
    · simpa only [ite_eq_left k] using t x i
    · simpa only [ite_eq_right k] using p x i
  total := by
    rintro J H u n t l ⟨a,b,v,w,e⟩
    refine ⟨_,_,F.total t l v,F.total t l w,fun x => ?_⟩
    simp only [e,Finset.sum_add_distrib,Finset.sum_mul]

end Family
#print axioms Family.adjoin
end PairedInteger.Radical
end
