import RadicalFibre

noncomputable section
namespace PairedInteger.Radical
open Complexity (Word)
open ConvexUnfolding FreeNet.BitGrid
open SaddleMount.EffectivePlane SaddleMount.TrianglePair.Approx.Quant
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word} {f g : X → ℝ}

open scoped Classical
variable {J : X → Type} {r : X → ℝ} {a b : ∀ x, J x → ℝ}


def Control (s : X → Word) (f : X → ℝ) :=
  ∀ (Y : Type) (u : Y → Word) (p : Y → Prop) (v : Subtype p → X),
  Computes (fun z => u z.val) (fun z => s (v z)) →
  ∀ F : Family u, ∃ G : Family u, (∀ x, F.core.mem x → G.core.mem x) ∧
    (∀ (K : Y → Type) (a : ∀ y, K y → ℝ), F.row a → G.row a) ∧
    ∃ g, G.core.mem g ∧ ∀ z : Subtype p, g z.val = f (v z)

namespace Control

theorem basic {q : X → ℚ} (h : Q s q) : Control s (fun i => (q i:ℝ)) := by
  intro Y u p v w F
  obtain ⟨M,k,e⟩ := Computes.lift h v w
  let a := fun y => if d : p y then (q (v ⟨y,d⟩):ℝ) else 0
  have t : Computes u (fun y => M (u y)) := (Computes.source u).map k
  refine ⟨F,fun _ => id,fun _ _ => id,a,F.core.rational ⟨_,Tally.length t,?_⟩,fun z => dite_eq_left z.property⟩
  intro y
  dsimp only [a]
  split
  · rename_i d
    rw [show M (u y) = qcode (q (v ⟨y,d⟩)) from e ⟨y,d⟩]
    exact q_height le_rfl
  exact Height.zero.mono (Nat.zero_le _)

theorem full (h : Control s f) (F : Family s) :
    ∃ G : Family s, (∀ x, F.core.mem x → G.core.mem x) ∧ G.core.mem f := by
  obtain ⟨G,j,_,q,m,e⟩ := h X s (fun _ => True) Subtype.val
    (Computes.source _) F
  exact ⟨G,j,G.core.extend m (fun x => e ⟨x,trivial⟩)⟩

theorem bound (h : Control s f) : Bounded s f := by
  obtain ⟨G,_,k⟩ := full h (family s)
  exact G.core.bound k

theorem binary (op : ℝ → ℝ → ℝ)
    (k : ∀ {Y : Type} {u : Y → Word} (F : Field u) {a b}, F.mem a → F.mem b →
      F.mem (fun y => op (a y) (b y))) (h : Control s f) (j : Control s g) :
    Control s (fun i => op (f i) (g i)) := by
  intro Y u p v w F
  obtain ⟨G,l,L,t,d,e⟩ := h Y u p v w F
  obtain ⟨H,m,M,r,z,b⟩ := j Y u p v w G
  exact ⟨H,fun x a => m x (l x a),fun K y z => M K y (L K y z),_,k H.core (m _ d) z,fun x => congrArg₂ op (e x) (b x)⟩

theorem add (h : Control s f) (j : Control s g) : Control s (fun i => f i + g i) :=
  binary (·+·) (fun F => F.add) h j

theorem mul (h : Control s f) (j : Control s g) : Control s (fun i => f i * g i) :=
  binary (·*·) (fun F => F.mul) h j

theorem neg (h : Control s f) : Control s (fun i => - f i) := by
  intro Y u p v w F
  obtain ⟨G,l,L,t,d,e⟩ := h Y u p v w F
  exact ⟨G,l,L,_,G.core.neg d,fun z => congrArg Neg.neg (e z)⟩

theorem inv (h : Control s f) : Control s (fun i => (f i)⁻¹) := by
  intro Y u p v w F
  obtain ⟨G,l,L,t,d,e⟩ := h Y u p v w F
  exact ⟨G,l,L,_,G.core.inv d,fun z => congrArg Inv.inv (e z)⟩

theorem sqrt (h : Control s f) : Control s (fun i => Real.sqrt (f i)) := by
  intro Y u p v w F
  obtain ⟨G,l,L,t,d,e⟩ := h Y u p v w F
  exact ⟨G.adjoin d,fun x a => G.core.old t (l x a),fun K y z => G.old t (L K y z),_,G.core.generator t,
    fun z => congrArg Real.sqrt (e z)⟩

theorem separated (h : Control s f) :
    ∃ n : X → ℕ, Tally s n ∧ ∀ x, f x ≠ 0 → 1/2^(n x) ≤ |f x| := by
  obtain ⟨n,k,z⟩ := bound (inv h)
  refine ⟨n,k,fun i p => ?_⟩
  have v := z i
  rw [abs_inv] at v
  rw [one_div]
  exact (inv_le_comm₀ (by positivity) (abs_pos.mpr p)).mpr v

end Control
#print axioms Control.sqrt
#print axioms Control.separated
end PairedInteger.Radical
end
