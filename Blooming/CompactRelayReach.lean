import CompactRelayCore

noncomputable section
namespace FreeNet.CompactRelay
open scoped Classical
open Relation
variable {E V : Type} [Fintype V]

theorem reverse {P : (E → Bool) → Prop} {a b : E → Bool} (h : Flip P a b) : Flip P b a := by
  obtain ⟨ha,hb,k,ne,rest⟩ := h
  exact ⟨hb,ha,k,ne.symm,fun j hj => (rest j hj).symm⟩

theorem backward {P : (E → Bool) → Prop} {a b : E → Bool}
    (h : ReflTransGen (Flip P) a b) : ReflTransGen (Flip P) b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head (reverse step) ih

variable (G : Network E V)

def sweep (a : E → Bool) (k : E) (t : ℕ) : Edge G → Bool
  | .inl ⟨i,s⟩ => if i = k then decide (t ≤ s.val) else a i
  | .inr _ => true

theorem sweep_legal {a b : E → Bool} {k : E}
    (h : Flip G.legal a b) (ha : a k = false) (hb : b k = true) (t : ℕ) :
    (net G).legal (sweep G a k t) := by
  apply (legal_iff G _).mpr
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro j
    apply holds_mono _ (G.common h j)
    intro i hi
    by_cases e : i = k
    · subst i
      have h1 := hi.1
      have h2 := hi.2
      unfold Network.inward at h1 h2
      grind
    · simpa [sweep,read,e] using (show a i = G.pos j i from hi.1)
  · rintro ⟨i,l⟩
    by_cases e : i = k
    · simp [prev,next,sweep,e]
      omega
    · simp [prev,next,sweep,e]

theorem sweep_up {a b : E → Bool} {k : E} (h : Flip G.legal a b)
    (ha : a k = false) (hb : b k = true) (rest : ∀ i, i ≠ k → a i = b i) :
    ReflTransGen (Flip (net G).legal) (copy G a) (copy G b) := by
  let n := 2*Fintype.card (Uses G k)+1
  have start : sweep G a k n = copy G a := by
    funext q
    rcases q with ⟨i,s⟩|l
    · by_cases e : i = k
      · subst i; simp [sweep,copy,ha,show ¬ n ≤ s.val from s.isLt.not_ge]
      · simp [sweep,copy,e]
    · rfl
  have done : sweep G a k 0 = copy G b := by
    funext q
    rcases q with ⟨i,s⟩|l
    · by_cases e : i = k
      · subst i; simp [sweep,copy,hb]
      · simp [sweep,copy,e,rest i e]
    · rfl
  have trace : ∀ t ≤ n, ReflTransGen (Flip (net G).legal) (sweep G a k t) (sweep G a k 0) := by
    intro t
    induction t with
    | zero => intro; exact .refl
    | succ t ih =>
      intro ht
      let q : Edge G := .inl ⟨k,⟨t,ht⟩⟩
      refine .head ⟨sweep_legal G h ha hb _,sweep_legal G h ha hb _,q,?_,?_⟩ (ih (by omega))
      · simp [q,sweep]
      · rintro (⟨i,s⟩|l) hn
        · by_cases e : i = k
          · subst i
            have ne : s.val ≠ t := by
              intro eq
              exact hn (congrArg (fun z : Slot G k => Sum.inl (⟨k,z⟩ : Σ i, Slot G i)) (Fin.ext eq))
            simp [sweep,show (t+1 ≤ s.val) = (t ≤ s.val) by exact propext (by omega)]
          · simp [sweep,e]
        · rfl
  rw [← start,← done]
  exact trace n le_rfl

theorem lift {a b : E → Bool} (h : Flip G.legal a b) :
    ReflTransGen (Flip (net G).legal) (copy G a) (copy G b) := by
  obtain ⟨k,ne,rest⟩ := h.2.2
  cases ha : a k
  · exact sweep_up G h ha (by grind) rest
  · exact backward (sweep_up G (reverse h) (by grind) ha (fun i hi => (rest i hi).symm))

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
end FreeNet.CompactRelay
