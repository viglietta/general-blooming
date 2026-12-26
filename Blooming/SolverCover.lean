import SolverReach
import Mathlib.Topology.Connected.PathConnected

namespace Bridge.Succinct
open SingleCut Set
variable {X : Type*} [TopologicalSpace X] {I : Type}
    {s : Set X} {U : I → Set X} {E : I → I → Prop}

structure Cover (s : Set X) (U : I → Set X) (E : I → I → Prop) : Prop where
  cover : ⋃ i, U i = s
  inside : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, JoinedIn s a b
  sound : ∀ i j, E i j → ∀ a ∈ U i, ∀ b ∈ U j, JoinedIn s a b
  live : ∀ i j, E i j → (U i).Nonempty ∧ (U j).Nonempty
  touch : ∀ i j, ∀ x ∈ U j, x ∈ closure (U i) → E i j ∧ E j i

theorem reach_of_preconnected [Finite I] {t : Set X}
    (cover : ⋃ i, U i = s)
    (touch : ∀ i j, ∀ x ∈ U j, x ∈ closure (U i) → Reach E i j ∧ Reach E j i)
    (ht : IsPreconnected t) (hs : t ⊆ s)
    {i j : I} {a b : X} (ha : a ∈ t) (hi : a ∈ U i) (hb : b ∈ t) (hj : b ∈ U j) :
    Reach E i j := by
  let R := {k | Reach E i k}
  let side (D : Set I) := ⋃ k : D, closure (U k.val)
  have closed (D : Set I) : IsClosed (side D) :=
    isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have put {D : Set I} {x : X} {k : I} (hk : k ∈ D) (hx : x ∈ U k) : x ∈ side D :=
    mem_iUnion.mpr ⟨⟨k,hk⟩,subset_closure hx⟩
  have exists_piece {x : X} (hx : x ∈ t) : ∃ k, x ∈ U k :=
    mem_iUnion.mp (cover.symm ▸ hs hx)
  have split : t ⊆ side R ∪ side Rᶜ := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_piece hx
    by_cases e : k ∈ R
    · exact Or.inl (put e hk)
    · exact Or.inr (put e hk)
  by_contra no
  obtain ⟨x,hx,hl,hr⟩ := isPreconnected_closed_iff.mp ht _ _ (closed R) (closed Rᶜ) split
    ⟨a,ha,put (D:=R) (Reach.refl _) hi⟩ ⟨b,hb,put (D:=Rᶜ) no hj⟩
  obtain ⟨k,hk⟩ := exists_piece hx
  obtain ⟨l,lu⟩ := mem_iUnion.mp hl
  obtain ⟨r,ru⟩ := mem_iUnion.mp hr
  have path : Reach E i l.val := l.property
  exact r.property (path.trans ((touch l.val k x hk lu).1.trans (touch r.val k x hk ru).2))

namespace Cover
variable (h : Cover s U E)
include h

theorem joined_of_reach {i j : I} (r : Reach E i j) :
    ∀ a ∈ U i, ∀ b ∈ U j, JoinedIn s a b := by
  induction r with
  | refl i => exact h.inside i
  | @step i k j e _ ih =>
    intro a ha b hb
    obtain ⟨x,hx⟩ := (h.live _ _ e).2
    exact (h.sound i k e a ha x hx).trans (ih x hx b hb)

variable [Finite I]

theorem joined_iff_at {i j : I} {a b : X} (ha : a ∈ U i) (hb : b ∈ U j) :
    JoinedIn s a b ↔ Reach E i j := by
  refine ⟨fun p => ?_, fun r => h.joined_of_reach r a ha b hb⟩
  have hc := (isPathConnected_pathComponentIn p.source_mem).isConnected
  exact reach_of_preconnected h.cover (fun i j x hx hu =>
    ⟨.single (h.touch i j x hx hu).1,.single (h.touch i j x hx hu).2⟩)
    hc.isPreconnected pathComponentIn_subset (mem_pathComponentIn_self p.source_mem) ha p hb

theorem joined_iff (a b : X) :
    JoinedIn s a b ↔ ∃ i j, a ∈ U i ∧ b ∈ U j ∧ Reach E i j := by
  constructor
  · intro p
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover.symm ▸ p.source_mem : a ∈ ⋃ i, U i)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.cover.symm ▸ p.target_mem : b ∈ ⋃ j, U j)
    exact ⟨i,j,hi,hj,(h.joined_iff_at hi hj).mp p⟩
  · rintro ⟨i,j,hi,hj,r⟩
    exact h.joined_of_reach r a hi b hj

end Cover
#print axioms reach_of_preconnected
#print axioms Cover.joined_iff_at
#print axioms Cover.joined_iff
end Bridge.Succinct
