import SolverContactRadiusWitness

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (fst snd project)
open Pair (len good)
noncomputable section

structure Samples {X : Type} [TopologicalSpace X] {I : Type}
    (K : Set X) (p : I → X) : Prop where
  valid : ∀ i, p i ∈ K
  cover : ∀ x ∈ K, ∃ i, JoinedIn K x (p i)

variable {n m k : ℕ} {P : Term} {le : m ≤ n} {I J : Type}
    {u : I → Packet n (outer k)} {p : J → Pair.Data n m k}

def directed (n m k : ℕ) (P : Term) (u : I → Packet n (outer k)) (p : J → Pair.Data n m k)
    (i j : I) :=
  ∃ a, JoinedIn (state n (outer k) P) (u i) (fst (len n k) m (p a)) ∧
    JoinedIn (state n (outer k) P) (u j) (snd (len n k) m (p a))

def adjacent (n m k : ℕ) (P : Term) (u : I → Packet n (outer k)) (p : J → Pair.Data n m k)
    (i j : I) :=
  directed n m k P u p j i ∨ directed n m k P u p i j

theorem directed_iff (h : Samples {z | good le P k z} p) (i j : I) :
    directed n m k P u p i j ↔ edge le P k (u i) (u j) := by
  rw [Pair.edge_iff]
  constructor
  · rintro ⟨a,l,r⟩
    exact ⟨_,h.valid a,l,r⟩
  · rintro ⟨z,hz,l,r⟩
    obtain ⟨a,path⟩ := h.cover z hz
    refine ⟨a,l.trans ?_,r.trans ?_⟩
    · apply (path.map (Layout.fst_cont _ _).continuousOn).mono
      rintro _ ⟨w,hw,rfl⟩
      exact (Pair.lower hw).1
    · apply (path.map (Layout.snd_cont _ _).continuousOn).mono
      rintro _ ⟨w,hw,rfl⟩
      exact (Pair.lower hw).2.1

theorem adjacent_iff (h : Rounded le P k)
    (v : Samples (state n (outer k) P) u) (w : Samples {z | good le P k z} p) (i j : I) :
    adjacent n m k P u p i j ↔ Signs.incident (shadow le P k (u i)) (shadow le P k (u j)) :=
  (or_congr (directed_iff w j i) (directed_iff w i j)).trans
    (h.incident_iff (v.valid i) (v.valid j)).symm

theorem sample_cover (h : Rounded le P k)
    (v : Samples (state n (outer k) P) u) {x : Vec n} (hx : x ∈ locus n P) :
    ∃ i, shadow le P k (u i) = project le '' part n P x := by
  obtain ⟨z,hz,e⟩ := h.cover hx
  obtain ⟨i,hp⟩ := v.cover z hz
  have q := group_joined (z:=z) (w:=u i) (P:=P) hp
  refine ⟨i,?_⟩
  rw [← e,shadow,shadow,part,part,pathComponentIn_congr q]

#print axioms adjacent_iff
#print axioms sample_cover
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
