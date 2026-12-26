import DividerPrepared

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
  {D : ℝ} (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D)
  (A : U → Angles I) (p : U → Signals I)

def within (x : U) := ClosedBox (p x) ∧ ((A x).pose Z S (p x)).Closed r D

def free (x : U) := (((A x).pose Z S (p x)).picture (Z.board S)).Safe

include hD

theorem necessary
    (hc : Continuous p)
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, within Z S A p x → free Z S A p x)
    {s t : U} (hs : within Z S A p s)
    (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ ((A t).pose Z S (p t)).Open r D)) :
    I.canReverse := by
  apply Pose.necessary Z S (fun x => (A x).pose Z S (p x)) hc _ _ _ _
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x a b => (A x).prepared Z S hD (p x) a b)
    (fun x a b => safe x ⟨a,b⟩) hs.1 hs.2 ha ht
  · intro i
    simp only [Angles.pose,Angles.left,Angles.pL,Lever.pivotL]
    exact hsn _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.left,Angles.pL,Lever.pivotL]
    exact hcs _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.right,Angles.pR,Lever.pivotR]
    exact hsn _ (by omega)
  · intro i
    simp only [Angles.pose,Angles.right,Angles.pR,Lever.pivotR]
    exact hcs _ (by omega)

theorem obstruction
    (hc : Continuous p)
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    {s t : U} (hs : within Z S A p s)
    (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ ((A t).pose Z S (p t)).Open r D))
    (no : ¬ I.canReverse) :
    ∃ x, within Z S A p x ∧
    ∃ l k : Blade I, l ≠ k ∧
    ∃ a ∈ interior (convexHull ℝ ((Z.board S).generators l)),
    ∃ b ∈ interior (convexHull ℝ ((Z.board S).generators k)),
      ((A x).pose Z S (p x)).put (Z.board S) l a =
      ((A x).pose Z S (p x)).put (Z.board S) k b := by
  by_contra bad
  apply no
  refine necessary Z S hD A p hc hsn hcs ?_ hs ha ht
  intro x hx l k ne a hA b hB e
  exact bad ⟨x,hx,l,k,ne,a,hA,b,hB,e⟩

#print axioms necessary
#print axioms obstruction
end FreeNet.Distributed.Twelve
