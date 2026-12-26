import SolverCover
import SolverLabels
import SolverQuantify

namespace Bridge.Succinct
open Complexity GateInit ConvexUnfolding SectionE.RegisteredPairMaps
open Workspace (Space)
open Emit (ones)
open SourceSpace (Bits)

namespace Labels
variable {X : Type} (L : Labels X) {s : X → Word}
theorem decides (h : L.Effective s) :
    ∃ f : X → Bool, Space s (fun x => [f x]) ∧ ∀ x, f x = true ↔ L.Connected x := by
  obtain ⟨g,a,b⟩ := Space.existsWord (s:=extend s) (fun y => L.width y.1)
    (fun y => L.atPair y.1 y.2) (fst_space h.width) (L.pair_space h)
  obtain ⟨f,p,q⟩ := Space.existsWord L.width (fun x i => g (x,i)) h.width a
  exact ⟨f,p,fun x => by simp only [q,b,connected_iff]⟩

theorem finite_bits (n : ℕ) : Finite (Bits n) := by
  have h : Function.Surjective (fun i : Fin (2^n) => SourceSpace.decode n i.val) := by
    intro x
    obtain ⟨i,hi,e⟩ := SourceSpace.covers n x
    exact ⟨⟨i,hi⟩,e⟩
  exact Finite.of_surjective _ h

section
variable {Y : X → Type} [∀ x, TopologicalSpace (Y x)]
  (S : ∀ x, Set (Y x)) (p q : ∀ x, Y x) (U : ∀ x, Bits (L.width x) → Set (Y x))
structure Realizes : Prop where
  regions : ∀ x, Cover (S x) (U x)
    (fun i j => L.edge (L.context x) i.val j.val = true)
  source : ∀ x (i : Bits (L.width x)), L.accept false x i.val = true ↔ p x ∈ U x i
  target : ∀ x (i : Bits (L.width x)), L.accept true x i.val = true ↔ q x ∈ U x i

theorem correct (h : L.Realizes S p q U) (x : X) :
    L.Connected x ↔ JoinedIn (S x) (p x) (q x) := by
  have := finite_bits (L.width x)
  rw [(h.regions x).joined_iff]
  simp only [Connected,h.source,h.target]

theorem joined_space (a : L.Effective s) (h : L.Realizes S p q U) :
    ∃ f : X → Bool, Space s (fun x => [f x]) ∧
      ∀ x, f x = true ↔ JoinedIn (S x) (p x) (q x) := by
  obtain ⟨f,b,g⟩ := L.decides a
  exact ⟨f,b,fun x => (g x).trans (L.correct S p q U h x)⟩
end

#print axioms decides
#print axioms joined_space
end Labels
end Bridge.Succinct
