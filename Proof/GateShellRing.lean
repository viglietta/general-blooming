import GateShellEuler
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {q : ℕ} {B : Type} {μ t η δ : ℝ} {m : B → Support q}

variable {α : Type} (V : α → Set Point) (p : Point) (a b c d : α)

def touch (a b : α) := ¬(V a ∩ V b).Subsingleton

structure FaceRing : Prop where
  cover : ∀ i, p ∈ V i ↔ i = a ∨ i = b ∨ i = c ∨ i = d
  rib : touch V c d
  ends : a = b ∨ touch V a b
  near : touch V a c
  far : touch V b d
  apart : a ≠ b → ¬touch V a d ∧ ¬touch V b c
  single : a = b → (V a ∩ V c ∩ V d).Subsingleton

variable {V p a b c d}
theorem touch.flip (h : touch V a b) : touch V b a := by rw [touch,Set.inter_comm]; exact h

namespace FaceRing
variable {D : Data α} [Fintype α]
    (f : FaceRing V p a b c d)
    (ne : a ≠ c) (nf : a ≠ d) (ng : b ≠ c) (nh : b ≠ d) (nc : c ≠ d)
    (joint_spec : ∀ i j, joint D i j ↔ i ≠ j ∧ touch V i j)
    (corner_spec : ∀ i, p ∈ corners D i ↔ p ∈ V i)

theorem count {i j k : α} (t : j ≠ k) (e : ∀ m, joint D i m ∧ p ∈ corners D m ↔ m = j ∨ m = k) :
    (star D i p).card = 2 := by
  apply Finset.card_eq_two.mpr
  exact ⟨j,k,t,Finset.ext fun m => by simp only [star,Finset.mem_filter,Finset.mem_univ,true_and,
    e m,Finset.mem_insert,Finset.mem_singleton]⟩

include f ne nf ng nh nc joint_spec corner_spec in
theorem twice (i : α) (e : p ∈ V i) : (star D i p).card = 2 := by
  have g (x y) : joint D x y ∧ p ∈ corners D y ↔
      (x ≠ y ∧ touch V x y) ∧ (y = a ∨ y = b ∨ y = c ∨ y = d) := by
    rw [joint_spec,corner_spec,f.cover]
  have u := f.rib
  have t := f.near
  have w := f.far
  have v := u.flip
  have z := t.flip
  have y := w.flip
  by_cases h : a = b
  · subst b
    rcases (f.cover i).mp e with rfl|rfl|rfl|rfl
    · apply count nc
      intro m; rw [g]; grind
    · apply count nc
      intro m; rw [g]; grind
    · apply count nf
      intro m; rw [g]; grind
    · apply count ne
      intro m; rw [g]; grind
  obtain ⟨x,r⟩ := f.apart h
  have o : ¬touch V d a := fun l => x l.flip
  have l : ¬touch V c b := fun m => r m.flip
  have j := f.ends.resolve_left h
  have q := j.flip
  rcases (f.cover i).mp e with rfl|rfl|rfl|rfl
  · apply count ng
    intro m; rw [g]; grind
  · apply count nf
    intro m; rw [g]; grind
  · apply count nf
    intro m; rw [g]; grind
  · apply count ng
    intro m; rw [g]; grind

theorem shrink {S U : Set Point} (u : S.Subsingleton) (h : U ⊆ S) : U.Subsingleton :=
  fun _ a _ b => u (h a) (h b)

omit [Fintype α] in
include f in
theorem triple {i j k : α} (r : i ≠ j) (s : i ≠ k) (t : j ≠ k)
    (u : p ∈ V i) (v : p ∈ V j) (w : p ∈ V k) :
    (V i ∩ V j ∩ V k).Subsingleton := by
  have e := (f.cover i).mp u
  have g := (f.cover j).mp v
  have h := (f.cover k).mp w
  by_cases l : a = b
  · exact shrink (f.single l) (by
      rintro x ⟨⟨xi,xj⟩,xk⟩
      change (x ∈ V a ∧ x ∈ V c) ∧ x ∈ V d
      grind)
  obtain ⟨x,y⟩ := f.apart l
  have m : (a = i ∨ a = j ∨ a = k) ∧ (d = i ∨ d = j ∨ d = k) ∨
      (b = i ∨ b = j ∨ b = k) ∧ (c = i ∨ c = j ∨ c = k) := by grind
  rcases m with m|m
  · apply shrink (not_not.mp (show ¬¬(V a ∩ V d).Subsingleton from x))
    rintro z ⟨⟨zi,zj⟩,zk⟩
    change z ∈ V a ∧ z ∈ V d
    grind
  apply shrink (not_not.mp (show ¬¬(V b ∩ V c).Subsingleton from y))
  rintro z ⟨⟨zi,zj⟩,zk⟩
  change z ∈ V b ∧ z ∈ V c
  grind

#print axioms triple
#print axioms twice
end FaceRing
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
