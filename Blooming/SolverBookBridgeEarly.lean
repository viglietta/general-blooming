import SolverBookBridgeBudget

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

open Blade.Joint (ContinuousAtPoints Corner)
open Development Development.Reader
open Growth (Patch)
open Deform (Gap Slow)
variable {ι α : Type} [Fintype α] {P : Patch ι α}
    {D : Diagram P} {p q : α → Point} {f g : ι → Face}
    {Q : ι → ℝ → Placement} {A F B δ c M v : ℝ}

open Growth

structure Early (P : Patch ι α) (p : α → Point) (R : ι → Placement) (M c u : ℝ) where
  fixed : ι → Prop
  at_root : fixed P.root
  above : ∀ i, fixed i → fixed (P.parent i)
  still : ∀ i, fixed i → ∀ y, (R i).f y = y
  blocks : ∀ i, (∀ y, (R i).f y = (R (P.parent i)).f y) ∨ fixed (P.parent i)
  speed : ∀ i x, x ∈ P.corners i → dist ((R i).f (p x)) (p x) ≤ M*u
  margin : ∀ tag : α → ι, (∀ x, x ∈ P.corners (tag x)) →
    Gap (range P.corners) (Drive.positions R tag p) (c*u)

namespace Early

theorem blocks_of_rim {κ : Type} (F B : Rooted ι) (z : κ → Bool × ι)
    (R : Rim.Panel ι κ → Placement)
    (same : ∀ k y, (R (Rim.strip k 1)).f y = (R (Rim.strip k 0)).f y)
    (i : Rim.Panel ι κ) :
    (∀ y, (R i).f y = (R ((Rim.jacket F B z).parent i)).f y) ∨
      ∃ a, (Rim.jacket F B z).parent i = .inl a := by
  rcases i with j|⟨k,b⟩
  · exact .inr ⟨(Rim.spine F B).parent j,rfl⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) b with rfl|rfl
  · exact .inr ⟨_,(Rim.branch F B z k).2.2⟩
  left
  change ∀ y, (R (Rim.strip k 1)).f y = (R ((Rim.jacket F B z).parent (Rim.strip k 1))).f y
  rw [(Rim.branch F B z k).1.2]
  exact same k

def of_rim {κ : Type} {P : Patch (Rim.Panel ι κ) α} (F B : Rooted ι)
    (z : κ → Bool × ι) (tree : P.toRooted = Rim.jacket F B z)
    (R : Rim.Panel ι κ → Placement)
    (hold : ∀ i : Rim.Core ι, ∀ y, (R (.inl i)).f y = y)
    (same : ∀ k y, (R (Rim.strip k 1)).f y = (R (Rim.strip k 0)).f y)
    (speed : ∀ i x, x ∈ P.corners i → dist ((R i).f (p x)) (p x) ≤ M*u)
    (margin : ∀ tag : α → Rim.Panel ι κ, (∀ x, x ∈ P.corners (tag x)) →
      Gap (range P.corners) (Drive.positions R tag p) (c*u)) :
    Early P p R M c u where
  fixed i := ∃ a, i = .inl a
  at_root := by rw [tree]; exact ⟨(Rim.spine F B).root,rfl⟩
  above := by
    rintro _ ⟨a,rfl⟩
    rw [tree]
    exact ⟨(Rim.spine F B).parent a,rfl⟩
  still := by rintro _ ⟨a,rfl⟩; exact hold a
  blocks i := by rw [tree]; exact blocks_of_rim F B z R same i
  speed := speed
  margin := margin

variable {R : ι → Placement} (W : Early P p R M c u)
include W

def release (a : Rows D p f) (e : ∀ i, Q i u = R i) :
    Release a.linkage Q u M u where
  rest := W.fixed
  root := W.at_root
  up := W.above
  fixed i b y := by rw [e]; exact W.still i b y
  blocks i _ := by
    rw [e,e]
    rcases W.blocks i with z|z
    · exact .inl z
    refine .inr ⟨z,?_⟩
    change dist ((R i).f ((D.lower i .apex).get (f i))) ((D.lower i .apex).get (f i)) ≤ _
    rw [a.reads]
    exact W.speed _ _ (D.corner _ _)
  speed := dist_nonneg.trans (W.speed P.root _ (D.corner _ .apex))

theorem clears (a : Rows D p f) (e : ∀ i, Q i u = R i)
    (T : Budget.Robust P p q A F B δ M c v) (j : u ∈ Ioc (0:ℝ) 1) :
    Clears P a.linkage Q stretch p q D.home A F B δ u := by
  refine .inr ⟨M,u,c,v,early j.2,⟨W.release a e⟩,T.lo,T.hi,T.frame,
    ?_,?_,mul_pos T.survives j.1⟩
  · rw [Distinct,show (fun i => Q i u) = R from funext e]
    exact W.margin D.home a.marked.incident
  intro x
  rw [e]
  exact W.speed _ x (a.marked.incident x)

#print axioms of_rim
#print axioms clears
end Early
end TriangleTree.Book.BridgeMotion
