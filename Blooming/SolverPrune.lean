import SolverSweepGraph

namespace SingleCut.Reach

variable {J : Type} {R : J → J → Prop} {keep : J → Prop} {i j : J}

theorem prune (bypass : ∀ {a b c}, ¬keep b → R a b → R b c → R a c)
    (hi : keep i) (hj : keep j) :
    Reach R i j ↔ Reach (fun a b : Subtype keep => R a.val b.val) ⟨i,hi⟩ ⟨j,hj⟩ := by
  let E := fun a b : Subtype keep => R a.val b.val
  constructor
  · intro p
    suffices ∀ a b, Reach R a b → ∀ x : Subtype keep, x.val = a ∨ R x.val a →
        ∀ h : keep b, Reach E x ⟨b,h⟩ from this i j p ⟨i,hi⟩ (.inl rfl) hj
    intro a b q
    induction q with
    | refl a =>
      intro x edge h
      rcases edge with rfl|e
      · exact .refl _
      · exact .single e
    | @step a b c ab _ ih =>
      intro x edge hc
      by_cases ha : keep a
      · rcases edge with rfl|e
        · exact ih x (.inr ab) hc
        · exact .step (show E x ⟨a,ha⟩ from e) (ih _ (.inr ab) hc)
      · have xa : R x.val a := edge.resolve_left (fun eq => ha (eq ▸ x.property))
        exact ih x (.inr (bypass ha xa ab)) hc
  · intro p
    suffices ∀ a b, Reach E a b → Reach R a.val b.val from this _ _ p
    intro a b q
    induction q with
    | refl => exact .refl _
    | step edge _ ih => exact .step edge ih

end SingleCut.Reach

namespace FiniteDrawing.FiniteZero.Sweep.Track
open SingleCut

variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {a b c : Track K t}

theorem Meet.through (ab : Meet a b) (bc : Meet b c) (single : b.lo = b.hi) : Meet a c := by
  obtain ⟨i,j,ij,f⟩ := ab
  obtain ⟨k,l,kl,g⟩ := bc
  have eq : b.edge j = b.edge k := by simp [edge,single]
  refine ⟨i,l,ij.trans (eq.trans kl),?_⟩
  rw [connectedComponentIn_eq f,ij,port,eq]
  exact g

variable {J : Type} {f : J → Track K t} {keep : J → Prop} {i j : J}

theorem prune (proper : ∀ k, (f k).lo < (f k).hi → keep k) (hi : keep i) (hj : keep j) :
    Reach (fun a b => Meet (f a) (f b)) i j ↔
    Reach (fun a b : Subtype keep => Meet (f a.val) (f b.val)) ⟨i,hi⟩ ⟨j,hj⟩ := by
  apply Reach.prune _ hi hj
  intro a b c out ab bc
  exact ab.through bc (le_antisymm (f b).le (not_lt.mp (mt (proper b) out)))

theorem graph_prune [Finite J] {x y : X} (comp : IsCompact K) (cont : ContinuousOn t K)
    (align : ∀ a b, Aligned (f a) (f b)) (cover : ∀ z ∈ K, ∃ k, z ∈ (f k).piece)
    (hx : x ∈ (f i).piece) (hy : y ∈ (f j).piece)
    (proper : ∀ k, (f k).lo < (f k).hi → keep k) (hi : keep i) (hj : keep j) :
    y ∈ connectedComponentIn K x ↔
    Reach (fun a b : Subtype keep => Meet (f a.val) (f b.val)) ⟨i,hi⟩ ⟨j,hj⟩ :=
  (graph comp cont align cover hx hy).trans (prune proper hi hj)

theorem prune_right {L : Type} {g : J ⊕ L → Track K t}
    (right : ∀ k, (g (.inr k)).lo = (g (.inr k)).hi) :
    Reach (fun a b => Meet (g a) (g b)) (.inl i) (.inl j) ↔
    Reach (fun a b => Meet (g (.inl a)) (g (.inl b))) i j := by
  let keep' : J ⊕ L → Prop := Sum.elim (fun _ => True) (fun _ => False)
  have proper : ∀ k, (g k).lo < (g k).hi → keep' k := by
    rintro (k|k) h
    · trivial
    · exact (right k).not_lt h
  rw [prune (keep:=keep') proper (by trivial) (by trivial)]
  let left : J → Subtype keep' := fun a => ⟨.inl a,trivial⟩
  let proj : Subtype keep' → J := fun k => Sum.elim id (fun _ => i) k.val
  have same (k : Subtype keep') : Sum.inl (β:=L) (proj k) = k.val := by
    rcases k with ⟨a|a,h⟩
    · rfl
    · exact False.elim h
  constructor
  · intro p
    suffices ∀ x y : Subtype keep', Reach (fun a b : Subtype keep' => Meet (g a.val) (g b.val)) x y →
        Reach (fun a b => Meet (g (.inl a)) (g (.inl b))) (proj x) (proj y) from this _ _ p
    intro x y q
    induction q with
    | refl => exact .refl _
    | step h _ ih => exact .step (by rw [same,same]; exact h) ih
  · intro p
    suffices ∀ x y, Reach (fun a b => Meet (g (.inl a)) (g (.inl b))) x y →
        Reach (fun a b : Subtype keep' => Meet (g a.val) (g b.val)) (left x) (left y) from this _ _ p
    intro x y q
    induction q with
    | refl => exact .refl _
    | step h _ ih => exact .step h ih

#print axioms graph_prune
#print axioms prune_right

end FiniteDrawing.FiniteZero.Sweep.Track
