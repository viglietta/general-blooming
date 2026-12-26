import ForkRelayCore
import CompactRelayReach

noncomputable section
namespace FreeNet.ForkRelay
open scoped Classical
open Relation
variable {E V : Type} [Fintype V] [FreeNet.SerialTag V] (G : Network E V)

def rank : Edge G → ℕ
  | .inl p => 2*p.2.val
  | .inr p => 2*p.2.val+1

omit [FreeNet.SerialTag V] in
theorem rank_inj {p q : Edge G} (h : owner G p = owner G q) (he : rank G p = rank G q) :
    p = q := by
  rcases p with ⟨i,t⟩|⟨i,t⟩ <;> rcases q with ⟨k,s⟩|⟨k,s⟩ <;>
    simp only [owner,rank] at h he <;> subst k
  · have eq : t = s := Fin.ext (by omega)
    rw [eq]
  · omega
  · omega
  · have eq : t = s := Fin.ext (by omega)
    rw [eq]

omit [FreeNet.SerialTag V] in
theorem rank_lt (q : Edge G) : rank G q < 4*Fintype.card (Uses G (owner G q))+1 := by
  rcases q with ⟨k,s⟩|⟨k,s⟩
  · change 2*s.val < 4*Fintype.card (Uses G k)+1
    have h : s.val < 2*Fintype.card (Uses G k)+1 := s.isLt
    omega
  · change 2*s.val+1 < 4*Fintype.card (Uses G k)+1
    have h : s.val < 2*Fintype.card (Uses G k) := s.isLt
    omega

def sweep (a : E → Bool) (k : E) (t : ℕ) (q : Edge G) :=
  if owner G q = k then decide (t ≤ rank G q) else a (owner G q)

theorem sweep_legal {a b : E → Bool} {k : E}
    (h : Flip G.legal a b) (ha : a k = false) (hb : b k = true) (t : ℕ) :
    (net G).legal (sweep G a k t) := by
  apply (legal_iff G _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    apply CompactRelay.holds_mono _ (G.common h j)
    intro i hi
    by_cases e : i = k
    · subst i
      have h1 := hi.1
      have h2 := hi.2
      unfold Network.inward at h1 h2
      grind
    · simpa [sweep,e] using (show a i = G.pos j i from hi.1)
  · rintro ⟨i,l⟩
    by_cases e : i = k
    · subst i
      simp [CompactRelay.prev,CompactRelay.next,sweep,rank,owner]
      intro h
      have he := of_decide_eq_true h
      exact decide_eq_true (by omega)
    · simp [CompactRelay.prev,CompactRelay.next,sweep,owner,e]
  · rintro ⟨i,l⟩
    by_cases e : i = k
    · subst i
      simp [prev,next,CompactRelay.prev,CompactRelay.next,sweep,rank,owner]
      constructor <;> intro _ h <;> have he := of_decide_eq_true h <;> exact decide_eq_true (by omega)
    · simp [prev,next,CompactRelay.prev,CompactRelay.next,sweep,owner,e]

theorem sweep_up {a b : E → Bool} {k : E} (h : Flip G.legal a b)
    (ha : a k = false) (hb : b k = true) (rest : ∀ i, i ≠ k → a i = b i) :
    ReflTransGen (Flip (net G).legal) (copy G a) (copy G b) := by
  let n := 4*Fintype.card (Uses G k)+1
  have start : sweep G a k n = copy G a := by
    funext q
    by_cases e : owner G q = k
    · have lt := rank_lt G q
      rw [e] at lt
      simp [sweep,copy,e,ha,show ¬n ≤ rank G q from lt.not_ge]
    · simp [sweep,copy,e]
  have done : sweep G a k 0 = copy G b := by
    funext q
    by_cases e : owner G q = k
    · simp [sweep,copy,e,hb]
    · simp [sweep,copy,e,rest _ e]
  have trace : ∀ t, ReflTransGen (Flip (net G).legal) (sweep G a k t) (sweep G a k 0) := by
    intro t
    induction t with
    | zero => exact .refl
    | succ t ih =>
      by_cases eq : sweep G a k (t+1) = sweep G a k t
      · rw [eq]; exact ih
      have uniq (q : Edge G) (hn : sweep G a k (t+1) q ≠ sweep G a k t q) :
          owner G q = k ∧ rank G q = t := by
        by_cases e : owner G q = k
        · refine ⟨e,?_⟩
          by_contra ne
          have hh : t+1 ≤ rank G q ↔ t ≤ rank G q := by omega
          exact hn (by simp [sweep,e,hh])
        · exact (hn (by simp [sweep,e])).elim
      obtain ⟨q,hq⟩ := Function.ne_iff.mp eq
      obtain ⟨e,v⟩ := uniq q hq
      refine .head ⟨sweep_legal G h ha hb _,sweep_legal G h ha hb _,q,hq,?_⟩ ih
      intro p hp
      by_contra hn
      obtain ⟨f,w⟩ := uniq p hn
      exact hp (rank_inj G (f.trans e.symm) (w.trans v.symm))
  rw [← start,← done]
  exact trace n

theorem lift {a b : E → Bool} (h : Flip G.legal a b) :
    ReflTransGen (Flip (net G).legal) (copy G a) (copy G b) := by
  obtain ⟨k,ne,rest⟩ := h.2.2
  cases ha : a k
  · exact sweep_up G h ha (by grind) rest
  · exact CompactRelay.backward (sweep_up G (CompactRelay.reverse h) (by grind) ha (fun i hi => (rest i hi).symm))

theorem reflect {x y : Edge G → Bool} (h : Flip (net G).legal x y) :
    ReflTransGen (Flip G.legal) (project G x) (project G y) := by
  by_cases eq : project G x = project G y
  · rw [eq]
  obtain ⟨k,ne⟩ := Function.ne_iff.mp eq
  obtain ⟨hx,hy,j,_,rest⟩ := h
  have hk : Sum.inl ⟨k,middle G k⟩ = j := by
    by_contra hn
    exact ne (rest _ hn)
  refine .single ⟨project_legal G hx,project_legal G hy,k,ne,?_⟩
  intro i hi
  apply rest
  rw [← hk]
  simp [hi]

theorem project_reach {x y : Edge G → Bool} (h : ReflTransGen (Flip (net G).legal) x y) :
    ReflTransGen (Flip G.legal) (project G x) (project G y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (reflect G step)

theorem reach_iff (a b : E → Bool) :
    ReflTransGen (Flip (net G).legal) (copy G a) (copy G b) ↔ ReflTransGen (Flip G.legal) a b := by
  constructor
  · exact fun h => project_reach G h
  intro h
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (lift G step)

#print axioms reach_iff
end FreeNet.ForkRelay
