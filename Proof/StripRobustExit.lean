import StripRobustGuard

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

namespace Pose.Buffered
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {P : Pose I}

theorem internal (h : P.Prepared Z S) (box : P.Closed r D)
    (safe : P.Buffered (Z.board S)) : P.Open r D := by
  constructor
  · intro i
    have a := (box.1 i).1.lt_of_ne (fun eq => contactL h i eq safe)
    have e := (h.ready (Z.P.left (i,false)) (Z.P.right (i.castSucc,false))).leftPath
    have n : 2*i.val < (P.scene (Z.board S) (Z.P.left (i,false))
        (Z.P.right (i.castSucc,false))).m := by
      simp only [scene,Z.D.left_phase]
      omega
    exact ⟨a,real_cos (e.ok _ n).circle a (ceiling S (by omega)) (box.1 i).2⟩
  · intro i
    have a := (box.2 i).1.lt_of_ne (fun eq => contactR h i eq safe)
    have e := (h.ready (Z.P.left (i,false)) (Z.P.right (i.succ,false))).rightPath
    have n : 2*i.val+1 < (P.scene (Z.board S) (Z.P.left (i,false))
        (Z.P.right (i.succ,false))).n := by
      simp only [scene,Z.D.right_phase,Fin.val_succ]
      omega
    exact ⟨a,real_cos (e.ok _ n).circle a (ceiling S (by omega)) (box.2 i).2⟩

theorem logic (h : P.Prepared Z S) (safe : P.Buffered (Z.board S))
    {p : FreeNet.Distributed.Room (Bits I) (Rows I)} (hl : ∀ l, P.s l = readL p l) (hr : ∀ k, P.t k = readR p k) :
    misses (padded I) (selector I) (marked I) p := by
  intro l k a b test hs ht
  rw [← hl] at hs
  rw [← hr] at ht
  change entry I l k = some (a,b) at test
  have present : (entry I l k).isSome := by rw [test]; rfl
  obtain ⟨u,d⟩ := safe l k
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩))
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩))
    (by rw [test];exact hs) (by rw [test];exact ht)
  rw [Board.ordinary _ test] at d
  exact d (u.ordinary (h.ready l k))


variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]

theorem necessary (Z : Scheme I) (S : Scale I r D) (P : U → Pose I)
    {p : U → FreeNet.Distributed.Room (Bits I) (Rows I)} (hc : Continuous p)
    (ls : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).sn)
    (lc : ∀ i : Fin (groups I), Continuous fun x => ((P x).L (2*i.val)).cs)
    (rs : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).sn)
    (rc : ∀ i : Fin (groups I), Continuous fun x => ((P x).R (2*i.val+1)).cs)
    (hl : ∀ x l, (P x).s l = readL (p x) l) (hr : ∀ x k, (P x).t k = readR (p x) k)
    (ready : ∀ x, ClosedBox (p x) → (P x).Closed r D → (P x).Prepared Z S)
    (safe : ∀ x, ClosedBox (p x) → (P x).Closed r D → (P x).Buffered (Z.board S))
    {s t : U} (hs : ClosedBox (p s)) (bs : (P s).Closed r D)
    (ha : Completes (bits (p s)) (init I)) (ht : ¬ (Interior (p t) ∧ (P t).Open r D)) :
    I.canReverse := by
  obtain ⟨cl,op⟩ := regions P r D ls lc rs rc
  apply (Twelve.reach I).mp
  apply escape (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    (GuardPadding.certificate (ForkTransfer.G I) _ _ (key := Distributed.key I) (key_complete I))
    hc ((box_closed hc).inter cl) ((inside_open hc).inter op)
    _ _ _ _ (s:=s) (t:=t) ⟨hs,bs⟩ ha ht
  · exact fun _ h => ⟨Interior.closed h.1,fun i => ⟨(h.2.1 i).1.le,(h.2.1 i).2.le⟩,
      fun i => ⟨(h.2.2 i).1.le,(h.2.2 i).2.le⟩⟩
  · exact fun _ h => h.1
  · intro x h out inside
    exact out ⟨inside,internal (ready x h.1 h.2) h.2 (safe x h.1 h.2)⟩
  · exact fun x h => logic (ready x h.1 h.2) (safe x h.1 h.2) (hl x) (hr x)


end Pose.Buffered

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
  {D : ℝ} (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D)
  (A : U → Angles I) (p : U → Signals I)

include hD

theorem robust_necessary
    (hc : Continuous p)
    (hsn : ∀ j < 2*groups I, Continuous fun x => (A x).sn j)
    (hcs : ∀ j < 2*groups I, Continuous fun x => (A x).cs j)
    (safe : ∀ x, within Z S A p x → ((A x).pose Z S (p x)).Buffered (Z.board S))
    {s t : U} (hs : within Z S A p s)
    (ha : Completes (bits (p s)) (init I))
    (ht : ¬ (Interior (p t) ∧ ((A t).pose Z S (p t)).Open r D)) :
    I.canReverse := by
  apply Pose.Buffered.necessary Z S (fun x => (A x).pose Z S (p x)) hc _ _ _ _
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


#print axioms robust_necessary
end FreeNet.Distributed.Twelve
end
