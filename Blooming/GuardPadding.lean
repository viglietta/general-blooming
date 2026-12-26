import GuardSlots
import ForkTransferCost

noncomputable section
namespace FreeNet.Distributed.GuardPadding
open scoped Classical
open Relation

section
variable {E V : Type} (G : Network E V) (p q : ℕ)

def net : Network (E ⊕ Fin p) (V ⊕ Fin q) where
  gate
    | .inl j => CompactRelay.rename Sum.inl (G.gate j)
    | .inr _ => .idle
  pos
    | .inl j, .inl i => G.pos j i
    | _, _ => true

def copy (a : E → Bool) : E ⊕ Fin p → Bool
  | .inl i => a i
  | .inr _ => true

def project {p : ℕ} (x : E ⊕ Fin p → Bool) (i : E) := x (.inl i)

@[simp] theorem project_copy (a : E → Bool) : project (copy p a) = a := rfl

theorem finish : copy p (fun _ : E => true) = fun _ => true := by
  funext i; cases i <;> rfl

theorem legal_iff (x : E ⊕ Fin p → Bool) :
    (net G p q).legal x ↔ G.legal (project x) := by
  have old (j : V) :
      ((net G p q).gate (.inl j)).holds ((net G p q).inward x (.inl j)) ↔
        (G.gate j).holds (G.inward (project x) j) :=
    CompactRelay.holds Sum.inl (G.gate j) ((net G p q).inward x (.inl j))
  refine ⟨fun h j => (old j).mp (h _),?_⟩
  rintro h (j|_)
  · exact (old j).mpr (h j)
  · trivial

theorem simple (hs : ∀ j, (G.gate j).simple) : ∀ j, ((net G p q).gate j).simple := by
  rintro (j|_)
  · change (CompactRelay.rename (Sum.inl : E → E ⊕ Fin p) (G.gate j)).simple
    have h := hs j
    cases e : G.gate j <;> rw [e] at h <;> simp [CompactRelay.rename,Gate.simple] at h ⊢ <;> exact h
  · trivial

theorem protectedOR (hp : G.protectedOR) : (net G p q).protectedOR := by
  rintro x hx (j|_)
  · exact CompactRelay.protected_mono Sum.inl (G.gate j)
      (p := (net G p q).inward x (.inl j)) (hp _ ((legal_iff G p q _).mp hx) j)
      (fun _ h => h)
  · trivial

theorem unary {j : V} (hu : ∃ i, G.gate j = .unary i) :
    ∃ i, (net G p q).gate (.inl j) = .unary i := by
  obtain ⟨i,hi⟩ := hu
  exact ⟨.inl i,by simp [net,hi,CompactRelay.rename]⟩

theorem lift {a b : E → Bool} (h : Flip G.legal a b) :
    Flip (net G p q).legal (copy p a) (copy p b) := by
  obtain ⟨ha,hb,i,ne,eq⟩ := h
  refine ⟨(legal_iff G p q _).mpr ha,(legal_iff G p q _).mpr hb,.inl i,ne,?_⟩
  rintro (k|_) hk
  · exact eq k (fun he => hk (congrArg Sum.inl he))
  · rfl

theorem reflect {x y : E ⊕ Fin p → Bool} (h : Flip (net G p q).legal x y) :
    ReflTransGen (Flip G.legal) (project x) (project y) := by
  by_cases e : project x = project y
  · rw [e]
  obtain ⟨i,ne⟩ := Function.ne_iff.mp e
  obtain ⟨hx,hy,j,_,rest⟩ := h
  have hi : Sum.inl i = j := by
    by_contra hn
    exact ne (rest _ hn)
  refine .single ⟨(legal_iff G p q _).mp hx,(legal_iff G p q _).mp hy,i,ne,?_⟩
  intro k hk
  apply rest
  rw [← hi]
  simp [hk]

theorem project_reach {x y : E ⊕ Fin p → Bool}
    (h : ReflTransGen (Flip (net G p q).legal) x y) :
    ReflTransGen (Flip G.legal) (project x) (project y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (reflect G p q step)

theorem reach_iff (a b : E → Bool) :
    ReflTransGen (Flip (net G p q).legal) (copy p a) (copy p b) ↔
    ReflTransGen (Flip G.legal) a b := by
  refine ⟨fun h => project_reach G p q h,?_⟩
  intro h
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (lift G p q step)

theorem certificate {a : E → Bool} {key : E}
    (cert : ∀ {b}, ReflTransGen (Flip G.legal) a b → b key = true →
      ReflTransGen (Flip G.legal) a (fun _ => true)) :
    ∀ {b}, ReflTransGen (Flip (net G p q).legal) (copy p a) b → b (.inl key) = true →
      ReflTransGen (Flip (net G p q).legal) (copy p a) (fun _ => true) := by
  intro b h hb
  rw [← finish (E:=E) p]
  exact (reach_iff G p q a _).mpr (cert (project_reach G p q h) hb)

theorem occurrence [Fintype V]
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2) :
    ∀ i, Nat.card {j // (((net G p q).gate j).band i).isSome} ≤ 2 := by
  rintro (i|i) <;> rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  · let U := Finset.univ.filter fun j => ((G.gate j).band i).isSome
    have hU : U.card ≤ 2 := by
      simpa only [U,Nat.card_eq_fintype_card,Fintype.card_subtype] using hd i
    refine (Finset.card_le_card ?_).trans
      (show (U.image (Sum.inl : V → V ⊕ Fin q)).card ≤ 2 from Finset.card_image_le.trans hU)
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rcases j with j|k
    · obtain ⟨e,he,ho⟩ := CompactRelay.exists_read (Sum.inl : E → E ⊕ Fin p) (G.gate j) (.inl i) h
      obtain rfl := Sum.inl.inj he
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,rfl⟩
    · simp [net,Gate.band] at h
  · refine (Finset.card_le_card (t := ∅) ?_).trans (by simp)
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rcases j with j|k
    · obtain ⟨e,he,_⟩ := CompactRelay.exists_read (Sum.inl : E → E ⊕ Fin p) (G.gate j) (.inr i) h
      contradiction
    · simp [net,Gate.band] at h

end

open ForkTransfer (E V G j₀ a)
open SaddleMount
variable {n : ℕ} (I : SingleCut.Instance n)

def budget := max 27 (max (Fintype.card (E I)) (Fintype.card (V I)))
def extraE := budget I - Fintype.card (E I)
def extraV := budget I + 20 - Fintype.card (V I)
abbrev Bits := E I ⊕ Fin (extraE I)
abbrev Rows := V I ⊕ Fin (extraV I)
abbrev padded : Network (Bits I) (Rows I) := net (G I) (extraE I) (extraV I)
abbrev init := copy (extraE I) (a I)
abbrev selector : Rows I := .inl (j₀ I)
abbrev marked : Bits I := .inl (Distributed.key I)

theorem lower : 27 ≤ budget I := le_max_left _ _

theorem card_bits : Fintype.card (Bits I) = budget I := by
  unfold Bits
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold extraE budget
  omega

theorem card_rows : Fintype.card (Rows I) = budget I + 20 := by
  unfold Rows
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold extraV budget
  omega

theorem linear : budget I ≤ (Source.Wire.wiring I).length + 27 := by
  have h := ForkTransfer.pin_strict I
  change Fintype.card (L (E I) ⊕ R (V I)) < _ at h
  rw [Fintype.card_sum,ForkTransfer.left_count,ForkTransfer.right_count] at h
  unfold budget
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

theorem slots :
    ∃ P : GuardSlots.Plan (padded I) (selector I) (marked I) (budget I + 14),
      P.cells.card = 4 * (budget I + 14) ∧
      (∀ l k, P.guard l k → rect (padded I) (selector I) (marked I) l k = none) ∧
      (∀ l, (P.totalL l).card ≤ 6 ∧ 2 + 2 * (P.totalL l).card ≤ 14) ∧
      (∀ k, (P.totalR k).card ≤ 6 ∧ 2 + 2 * (P.totalR k).card ≤ 14) :=
  GuardSlots.fourteen (padded I) (selector I) (marked I)
    (lower I) (card_bits I) (card_rows I)
    (occurrence (G I) _ _ (ForkTransfer.occurrence I))
    (unary (G I) _ _ (ForkTransfer.unary I))

#print axioms linear
#print axioms reach
#print axioms key_to_finish
#print axioms table_iff
#print axioms slots
end FreeNet.Distributed.GuardPadding
