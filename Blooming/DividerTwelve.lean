import DividerAllocation

noncomputable section
namespace FreeNet.Distributed.Twelve
open GuardPadding (net copy simple protectedOR occurrence unary legal_iff reach_iff certificate finish)
open Relation
open scoped Classical

open ForkTransfer (E V G j₀ a)
open SaddleMount
variable {n : ℕ} (I : SingleCut.Instance n)

def size := 40 + max (Fintype.card (E I)) (Fintype.card (V I))
def budget := 4 * size I
def groups := 5 * size I + 16
def extraE := budget I - Fintype.card (E I)
def extraV := budget I + 20 - Fintype.card (V I)
abbrev Bits := E I ⊕ Fin (extraE I)
abbrev Rows := V I ⊕ Fin (extraV I)
abbrev padded : Network (Bits I) (Rows I) := net (G I) (extraE I) (extraV I)
abbrev init := copy (extraE I) (a I)
abbrev selector : Rows I := .inl (j₀ I)
abbrev marked : Bits I := .inl (Distributed.key I)

theorem lower : 160 ≤ budget I := by unfold budget size; omega

theorem card_bits : Fintype.card (Bits I) = budget I := by
  unfold Bits
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold extraE budget size
  omega

theorem card_rows : Fintype.card (Rows I) = budget I + 20 := by
  unfold Rows
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold extraV budget size
  omega

theorem linear : size I ≤ (Source.Wire.wiring I).length + 40 := by
  have h := ForkTransfer.pin_strict I
  change Fintype.card (L (E I) ⊕ R (V I)) < _ at h
  rw [Fintype.card_sum,ForkTransfer.left_count,ForkTransfer.right_count] at h
  unfold size
  omega

theorem counts :
    Fintype.card (L (X (Bits I) (Rows I))) = 5 * budget I + 47 ∧
    Fintype.card (R (Y (Bits I) (Rows I))) = 5 * budget I + 65 :=
  GuardSlots.counts (card_bits I) (card_rows I)

theorem reach :
    ReflTransGen (Flip (padded I).legal) (init I) (fun _ => true) ↔ I.canReverse := by
  have h := reach_iff (G I) (extraE I) (extraV I) (a I) (fun _ => true)
  rw [finish] at h
  exact h.trans (ForkTransfer.reach I)

theorem key_to_finish {b : Bits I → Bool}
    (h : ReflTransGen (Flip (padded I).legal) (init I) b) (hb : b (marked I) = true) :
    ReflTransGen (Flip (padded I).legal) b (fun _ => true) := by
  have back : ReflTransGen (Flip (padded I).legal) b (init I) := by
    clear hb
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨hx,hy,k,ne,eq⟩ := step
      exact ih.head ⟨hy,hx,k,ne.symm,fun i hi => (eq i hi).symm⟩
  exact back.trans (certificate (G I) _ _ (key := Distributed.key I) (key_complete I) h hb)

theorem table_iff (S : Set (Room (Bits I) (Rows I)))
    (lo : clear (padded I) (selector I) (marked I) ⊆ S)
    (hi : ∀ r ∈ S, ClosedBox r → misses (padded I) (selector I) (marked I) r) :
    JoinedIn S (start (padded I) (init I)) Network.released ↔ I.canReverse :=
  (signal_iff (padded I) (selector I) (marked I)
    (simple (G I) _ _ (ForkTransfer.hs I))
    (protectedOR (G I) _ _ (ForkTransfer.hp I))
    ((legal_iff (G I) _ _ (init I)).mpr (ForkTransfer.ha I))
    (certificate (G I) _ _ (key := Distributed.key I) (key_complete I)) S lo hi).trans (reach I)

theorem assignment :
    ∃ P : GuardSlots.Plan (padded I) (selector I) (marked I) (groups I),
      Ends P ∧ Fintype.card (L (X (Bits I) (Rows I))) ≤ 4*groups I+1 ∧
      Fintype.card (R (Y (Bits I) (Rows I))) ≤ 4*groups I+2 := by
  have hl := supplyL (G I) (j₀ I) (Distributed.key I) (extraE I) (extraV I)
  have hr := supplyR (G I) (j₀ I) (Distributed.key I) (extraE I) (extraV I)
  obtain ⟨l,r⟩ := counts I
  have el : 3*size I + 40 ≤ extraE I := by unfold extraE budget size; omega
  have er : 3*size I + 60 ≤ extraV I := by unfold extraV budget size; omega
  have e₁ : Fintype.card (E I) + extraE I = budget I := by
    simpa only [Bits,Fintype.card_sum,Fintype.card_fin] using card_bits I
  have e₂ : Fintype.card (V I) + extraV I = budget I + 20 := by
    simpa only [Rows,Fintype.card_sum,Fintype.card_fin] using card_rows I
  rw [e₁] at hl
  rw [e₂] at hr
  simp only [budget] at l r hl hr
  obtain ⟨P,h⟩ := of_capacity (G:=padded I) (j₀:=selector I) (key:=marked I)
    (q:=groups I) (by unfold groups; omega) (by unfold groups; omega) (by unfold groups; omega)
    (le_trans (by unfold groups; omega) hl) (le_trans (by unfold groups; omega) hr)
  exact ⟨P,h,by unfold groups; omega,by unfold groups; omega⟩

theorem twelve :
    ∃ P : GuardSlots.Plan (padded I) (selector I) (marked I) (groups I),
      Fintype.card (L (X (Bits I) (Rows I))) ≤ 4*groups I+1 ∧
      Fintype.card (R (Y (Bits I) (Rows I))) ≤ 4*groups I+2 ∧
      P.cells.card = 4 * groups I ∧
      (∀ l k, P.guard l k → rect (padded I) (selector I) (marked I) l k = none) ∧
      (∀ l, Fits (P.totalL l) (fun k => singleL (rect (padded I) (selector I) (marked I) l k))) ∧
      (∀ k, Fits (P.totalR k) (fun l => singleR (rect (padded I) (selector I) (marked I) l k))) := by
  obtain ⟨P,e,l,r⟩ := assignment I
  exact ⟨P,l,r,P.cell_count,fun _ _ => P.unused,
    fits_left P e (occurrence (G I) _ _ (ForkTransfer.occurrence I)),
    fits_right P e (unary (G I) _ _ (ForkTransfer.unary I))⟩

#print axioms linear
#print axioms reach
#print axioms table_iff
#print axioms twelve
end FreeNet.Distributed.Twelve
