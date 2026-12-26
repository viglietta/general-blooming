import SolverTreePair

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rim
variable {α ι κ : Type} {F B : Rooted ι} {a : κ → Bool × ι} {s : ι → Set α}
    {u : κ → Bool → α} {v : Bool → α}

structure Fit (F B : Rooted ι) (a : κ → Bool × ι) (s : ι → Set α)
    (u : κ → Bool → α) (v : Bool → α) : Prop where
  front : Frame F s
  common : ∀ i j, B.adj i j ↔ F.adj i j
  ends : ∀ k, Function.Injective (u k)
  seam : Function.Injective v
  lies : ∀ k b, u k b ∈ s (a k).2
  bridge : ∀ b, v b ∈ s B.root

def mount (a : κ → Bool × ι) (u : κ → Bool → α) (k : κ) (b : Bool) : Label α κ :=
  name (a k).1 (u k b)

def mesh (a : κ → Bool × ι) (s : ι → Set α)
    (u : κ → Bool → α) (v : Bool → α) : Panel ι κ → Set (Label α κ)
  | .inl (.inl (.inl i)) => name false '' s i
  | .inl (.inr i) => name true '' s i
  | .inl (.inl (.inr i)) => pair (name false ∘ v) (name true ∘ v) i
  | .inr ⟨k,i⟩ => pair (mount a u k) (extra k) i

namespace Fit
variable (h : Fit F B a s u v)
include h

theorem mounted (k : κ) : Function.Injective (mount a u k) :=
  (faithful _).comp (h.ends k)

theorem triangular (i : Panel ι κ) : triangle (mesh a s u v i) := by
  rcases i with ((i|j)|i)|⟨k,j⟩
  · exact (h.front.three i).map (faithful _)
  · exact pair_tri ((faithful _).comp h.seam) ((faithful _).comp h.seam)
      (fun x y e => Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj e))) j
  · exact (h.front.three i).map (faithful _)
  exact pair_tri (h.mounted k) (fun x y e => congrArg Prod.snd (Sum.inr.inj e))
    (fun x y e => by cases e) j

theorem uses (x : Label α κ) : ∃ i, x ∈ mesh a s u v i := by
  rcases x with ⟨b,y⟩|⟨k,b⟩
  · obtain ⟨i,hy⟩ := h.front.uses y
    cases b
    · exact ⟨top i,y,hy,rfl⟩
    exact ⟨bottom i,y,hy,rfl⟩
  refine ⟨strip k 1,?_⟩
  cases b
  · exact .inr (.inr rfl)
  exact .inr (.inl rfl)

theorem attached (k : κ) : edge (mesh a s u v (strip k 0))
    (mesh a s u v (.inl (port (a k)))) := by
  apply base (h.mounted k)
  intro b
  unfold port
  cases eq : a k with
  | mk c i =>
    have g := h.lies k b
    rw [eq] at g
    unfold mount
    rw [eq]
    cases c <;> exact ⟨u k b,g,rfl⟩

#print axioms triangular
#print axioms attached
end Fit
end Rim
end
end TriangleTree.Growth
