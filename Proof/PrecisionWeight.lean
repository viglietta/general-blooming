import PrecisionRow

noncomputable section
namespace PairedInteger.Radical
open Complexity
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (Layout Listed list labels)
open FiniteDrawing.Binary (pack)
variable {E : X → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]


namespace Row
variable {E : X → Type} {l m : ∀ x, E x → ℝ}

theorem const (h : Tame s f) : Row s (fun x (_ : E x) => f x) := by
  intro Y u p v w J j F
  obtain ⟨G,g,k,r,y,e⟩ := h.self.1 Y u p v w F
  exact ⟨G,g,k,_,G.const y,fun z _ => e z⟩

theorem add (a : Row s l) (b : Row s m) : Row s (fun x i => l x i + m x i) := by
  intro Y u p v w J j F
  obtain ⟨G,g,k,r,y,e⟩ := a Y u p v w J j F
  obtain ⟨H,h,t,d,z,o⟩ := b Y u p v w J j G
  exact ⟨H,fun x z => h _ (g _ z),fun K a u => t K a (k K a u),_,H.add (t J r y) z,
    fun a i => congrArg₂ (·+·) (e a i) (o a i)⟩


theorem inv (a : Row s l) : Row s (fun x i => (l x i)⁻¹) := by
  intro Y u p v w J j F
  obtain ⟨G,g,k,r,y,e⟩ := a Y u p v w J j F
  exact ⟨G,g,k,_,G.inv y,fun z i => congrArg Inv.inv (e z i)⟩

theorem sub (a : Row s l) (b : Row s m) : Row s (fun x i => l x i - m x i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((const (Tame.one s).neg).mul b)

theorem div (a : Row s l) (b : Row s m) : Row s (fun x i => l x i / m x i) := by
  simpa only [div_eq_mul_inv] using a.mul b.inv

open SaddleMount

theorem row_aim {n : ∀ x, E x → ℕ} [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    (e : Listed s E) (u : Tame s f) (v : Tame s g)
    (h : Count (Computes.extend s (labels E)) (fun y => n y.1 y.2)) :
    Row s (fun x i => interceptAt (f x) (g x) (n x i)) := by
  obtain ⟨k,t,l⟩ := envelope e (n:=fun y => n y.1 y.2) h
  have b : Row s (fun x i => (n x i:ℝ)) := rational t
    (fun x i => Height.natural _ ((l x i).trans Nat.lt_two_pow_self.le))
  have m := b.add (const (Tame.one s))
  have z := (const ((Tame.numeral s 2).mul (u.pow 20))).mul m
  have w := const (E:=E) (v.mul ((Tame.one s).div (u.pow 3)))
  exact (m.add (z.mul w)).div ((const (Tame.one s)).sub (z.mul (const (u.pow 10))))

end Row
#print axioms Row.row_aim
end PairedInteger.Radical
end
