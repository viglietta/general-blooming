import ShellNet
import DividerWall
import DividerCertificate

noncomputable section
namespace FreeNet.Distributed.Divider
open SupportGuard SaddleMount SaddlePolygon
open scoped Classical

structure Picture (α : Type) where
  seeds : α → Set Point
  put : α → Point → SaddleShell.Point

def Picture.Safe {α : Type} (A : Picture α) :=
  ∀ i j, i ≠ j → ∀ x ∈ interior (convexHull ℝ (A.seeds i)),
    ∀ y ∈ interior (convexHull ℝ (A.seeds j)), A.put i x ≠ A.put j y

variable {α J U : Type} {r : ℝ} (B : Braces J U)

structure Trials (r : ℝ) (i : J) (x : U) (A : Picture α) where
  p : Bool → Sample
  good : ∀ b, (p b).Good B.D B.R B.T (B.rank i)
  lo : (p false).ideal ≤ -(1/2)
  hi : 1/2 ≤ (p true).ideal
  bound : ∀ b, |(p b).ideal| ≤ B.D
  tiny : 2*B.D*B.limit i ≤ r^44
  moving : Bool → α
  fixed : Bool → α
  distinct : ∀ b, moving b ≠ fixed b
  X : Bool → Point
  Y : Bool → Point
  common : ∀ b, A.put (moving b) (X b) = A.put (fixed b) (Y b)
  first : ∀ b, FullTest r (B.limit i/40)
    (movingError (p b) (B.rank i) (B.limit i) (B.sn i x) (B.cs i x))
    (A.seeds (moving b)) (X b).1 (X b).2
  second : ∀ b, FullTest r (B.limit i/40)
    (fixedError (p b) (B.rank i) (B.limit i))
    (A.seeds (fixed b)) (Y b).1 (Y b).2

theorem no_wall {i : J} {x : U} {A : Picture α} (hr : Pair.Small r)
    (T : Trials B r i x A) (hc : 0 ≤ B.cs i x) (hs : |B.sn i x| = B.limit i) :
    ¬ A.Safe := by
  obtain ⟨b,a,d⟩ := choose_end B.growth T.good (B.circle i x) hc hs (B.error i)
    T.lo T.hi T.bound T.tiny
  intro safe
  exact safe _ _ (T.distinct b) (T.X b) ((T.first b).inside hr a)
    (T.Y b) ((T.second b).inside hr d) (T.common b)

theorem internal {x : U} {A : Picture α} (hr : Pair.Small r) (h : B.closedAt x)
    (safe : A.Safe) (trial : ∀ i, |B.sn i x| = B.limit i → Nonempty (Trials B r i x A)) :
    B.openAt x := by
  intro i
  obtain ⟨hs,hc⟩ := h i
  have h' : |B.sn i x| < B.limit i := by
    rcases hs.eq_or_lt with e|e
    · obtain ⟨T⟩ := trial i e
      exact (no_wall B hr T hc e safe).elim
    exact e
  refine ⟨h',hc.lt_of_ne ?_⟩
  intro bad
  have a := B.circle i x
  rw [← bad] at a
  have t : |B.sn i x| < 1 := lt_trans h' (B.small i)
  nlinarith [abs_lt.mp t]

open Twelve (padded selector marked init Bits Rows Blade)
variable [Finite J] [TopologicalSpace U] [PreconnectedSpace U]

theorem necessary {n : ℕ} (I : SingleCut.Instance n) (hr : Pair.Small r)
    (F : U → Picture (Blade I)) (safe : ∀ x, (F x).Safe)
    {p : U → Room (Bits I) (Rows I)} (hc : Continuous p)
    (sine : ∀ i, Continuous (B.sn i)) (cosine : ∀ i, Continuous (B.cs i))
    (guards : ∀ x, ClosedBox (p x) → B.closedAt x →
      ∀ i, |B.sn i x| = B.limit i → Nonempty (Trials B r i x (F x)))
    (logic : ∀ x, ClosedBox (p x) → B.closedAt x → misses (padded I) (selector I) (marked I) (p x))
    {s t : U} (hs : ClosedBox (p s)) (bs : B.closedAt s)
    (ha : Completes (bits (p s)) (init I)) (ht : ¬ (Interior (p t) ∧ B.openAt t)) :
    I.canReverse := by
  have cl : IsClosed {x | B.closedAt x} := by
    simp only [Braces.closedAt,Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iInter fun i => (isClosed_le (sine i).abs continuous_const).inter
      (isClosed_le continuous_const (cosine i))
  have op : IsOpen {x | B.openAt x} := by
    simp only [Braces.openAt,Set.ofPred_forall,Set.ofPred_and]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt (sine i).abs continuous_const).inter
      (isOpen_lt continuous_const (cosine i))
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter cl) ((inside_open hc).inter op)
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs⟩ ha ht
  · exact fun _ h => ⟨Interior.closed h.1,fun i => ⟨(h.2 i).1.le,(h.2 i).2.le⟩⟩
  · exact fun _ h => h.1
  · intro x h out inside
    exact out ⟨inside,internal B hr h.2 (safe x) (guards x h.1 h.2)⟩
  · exact fun x h => logic x h.1 h.2

#print axioms no_wall
#print axioms necessary
end FreeNet.Distributed.Divider
