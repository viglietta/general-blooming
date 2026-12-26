import DividerObstruction
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

def home (I : SingleCut.Instance n) : Signals I := Distributed.start (padded I) (init I)
def rest (I : SingleCut.Instance n) : Angles I := ⟨fun _ => 0,fun _ => 1,by simp⟩

theorem home_inside (I : SingleCut.Instance n) : Interior (home I) :=
  start_in (padded I) ((GuardPadding.legal_iff (ForkTransfer.G I) _ _ (init I)).mpr
    (ForkTransfer.ha I))

theorem home_done (I : SingleCut.Instance n) : Completes (bits (home I)) (init I) :=
  enc_done (init I)

theorem end_out (I : SingleCut.Instance n) : ¬ Interior (Network.released : Signals I) := by
  intro h
  have e := h.1 (.inl (marked I))
  change |(5:ℝ)| < 4 at e
  norm_num at e

variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)

theorem rest_closed (p : Signals I) : ((rest I).pose Z S p).Closed r D := by
  constructor
  · intro i
    dsimp only [Angles.pose]
    rw [Angles.left]
    exact ⟨by rw [show ((rest I).pL Z S i).sn = 0 from rfl,abs_zero]
              exact (S.tiny (show 2*i.val ≤ 2*groups I by omega)).1.le,zero_le_one⟩
  · intro i
    dsimp only [Angles.pose]
    rw [Angles.right]
    exact ⟨by rw [show ((rest I).pR Z S i).sn = 0 from rfl,abs_zero]
              exact (S.tiny (show 2*i.val+1 ≤ 2*groups I by omega)).1.le,zero_le_one⟩

theorem cannot_exit (hD : RoomFor I D)
    {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (A : U → Angles I) (p : U → Signals I)
    (hc : Continuous p)
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, within Z S A p x → free Z S A p x)
    {s : U} (at_home : p s = home I) (still : A s = rest I)
    (no : ¬ I.canReverse) (t : U) :
    Interior (p t) ∧ ((A t).pose Z S (p t)).Open r D := by
  by_contra out
  apply no
  apply necessary Z S hD A p hc hsn hcs safe (s:=s) _ _ out
  · unfold within
    rw [at_home,still]
    exact ⟨(home_inside I).closed,rest_closed Z S _⟩
  · rw [at_home]
    exact home_done I

theorem clear_path (yes : I.canReverse) :
    JoinedIn (clear (padded I) (selector I) (marked I)) (home I) Network.released :=
  enough (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.protectedOR (ForkTransfer.G I) _ _ (ForkTransfer.hp I))
    ((GuardPadding.legal_iff (ForkTransfer.G I) _ _ (init I)).mpr (ForkTransfer.ha I))
    ((Twelve.reach I).mpr yes)

#print axioms cannot_exit
#print axioms clear_path
end FreeNet.Distributed.Twelve
