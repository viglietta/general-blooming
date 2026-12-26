import PrecisionSum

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


theorem larger_domain {Y : Type} {u : Y → Word} {p : Y → Prop}
    {n : Subtype p → ℕ} (h : Tally (fun z => u z.val) n) :
    ∃ m, Tally u m ∧ ∀ z : Subtype p, m z.val = n z := by
  obtain ⟨f,q,e⟩ := h
  exact ⟨_,Tally.length ((Computes.source u).map q),fun z =>
    (congrArg List.length (e z)).trans (Bridge.Emit.ones_length _)⟩

def Row (s : X → Word) {E : X → Type} (a : ∀ x, E x → ℝ) :=
  ∀ (Y : Type) (u : Y → Word) (p : Y → Prop) (v : Subtype p → X),
  Computes (fun z => u z.val) (fun z => s (v z)) →
  ∀ (J : Y → Type) (j : ∀ z : Subtype p, J z.val → E (v z)) (F : Family u),
  ∃ G : Family u, (∀ x, F.core.mem x → G.core.mem x) ∧
    (∀ (K : Y → Type) (a : ∀ y, K y → ℝ), F.row a → G.row a) ∧
    ∃ b : ∀ y, J y → ℝ, G.row b ∧ ∀ z i, b z.val i = a (v z) (j z i)

namespace Row
variable {E : X → Type} {l m : ∀ x, E x → ℝ}

theorem rational {n : X → ℕ} (k : Tally s n) (e : ∀ x i, Height (n x) (l x i)) :
    Row s l := by
  intro Y u p v w J j F
  obtain ⟨a,b,c⟩ := larger_domain (n:=fun z => n (v z)) (k.lift v w)
  let t := fun y (i : J y) => if d : p y then l (v ⟨y,d⟩) (j ⟨y,d⟩ i) else 0
  refine ⟨F,fun _ => id,fun _ _ => id,t,F.rat b ?_,fun z _ => dite_eq_left z.property⟩
  intro y i
  dsimp only [t]
  split
  · rename_i d
    rw [show a y = n (v ⟨y,d⟩) from c ⟨y,d⟩]
    exact e _ _
  exact Height.zero.mono (Nat.zero_le _)

theorem cut (P : ∀ x, E x → Prop) (a : Row s l) (b : Row s m) :
    Row s (fun x i => if P x i then l x i else m x i) := by
  intro Y u p v w J j F
  obtain ⟨G,g,k,r,y,e⟩ := a Y u p v w J j F
  obtain ⟨H,h,t,d,z,o⟩ := b Y u p v w J j G
  let D := fun y (i : J y) => ∃ q : p y, P (v ⟨y,q⟩) (j ⟨y,q⟩ i)
  refine ⟨H,fun x z => h _ (g _ z),fun K a u => t K a (k K a u),_,H.cut D (t J r y) z,fun a i => ?_⟩
  have eq : D a.val i ↔ P (v a) (j a i) :=
    ⟨fun ⟨_,l⟩ => l,fun l => ⟨a.property,l⟩⟩
  simp only [e a,o a,eq]

theorem mul (a : Row s l) (b : Row s m) : Row s (fun x i => l x i * m x i) := by
  intro Y u p v w J j F
  obtain ⟨G,g,k,r,y,e⟩ := a Y u p v w J j F
  obtain ⟨H,h,t,d,z,o⟩ := b Y u p v w J j G
  exact ⟨H,fun x z => h _ (g _ z),fun K a u => t K a (k K a u),_,H.mul (t J r y) z,
    fun a i => congrArg₂ (·*·) (e a i) (o a i)⟩

theorem sum [∀ x, Fintype (E x)] (t : Tally s (fun x => Fintype.card (E x)))
    (a : Row s l) : Control s (fun x => ∑ i, l x i) := by
  intro Y u p v w F
  obtain ⟨k,h,e⟩ := larger_domain (n:=fun z => Fintype.card (E (v z))) (t.lift v w)
  let d := fun z => (Fintype.equivFinOfCardEq (e z).symm).symm
  obtain ⟨G,g,G₁,r,j,b⟩ := a Y u p v w (fun y => Fin (k y)) (fun z i => d z i) F
  refine ⟨G,g,G₁,_,G.total h (fun y => (Fintype.card_fin _).le) j,fun z => ?_⟩
  exact Fintype.sum_equiv (d z) _ _ (b z)

end Row
#print axioms Row.sum
end PairedInteger.Radical
end
