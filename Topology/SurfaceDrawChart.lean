import SurfaceSides

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable {ends : E → Finset V} {sides : E → Finset F}

namespace Drawing
variable (D : Drawing ends sides)

theorem same_side (a b : Flag ends sides) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (e : trace D.vertex D.midpoint a s = trace D.vertex D.midpoint b t)
    (ps : 0 < s) : a.e = b.e := by
  have sub : sides b.e ⊆ sides a.e := by
    intro f h
    apply D.touches a hs ps f
    rw [e]
    exact D.side_mem b ht f h
  exact D.unique (Finset.eq_of_subset_of_card_le sub
    ((D.atlas.sides2 _).trans (D.atlas.sides2 _).symm).le).symm

theorem trace_eq (a b : Flag ends sides) (s t : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    trace D.vertex D.midpoint a s = trace D.vertex D.midpoint b t ↔
      s = t ∧ (s < 1 → a.x = b.x) ∧ (0 < s → a.e = b.e) := by
  constructor
  · intro eq
    rcases hs.1.eq_or_lt with z|pos
    · subst s
      have g := D.zero_side b a ht eq.symm
      exact ⟨g.1.symm,fun _ => g.2.symm,fun h => (lt_irrefl _ h).elim⟩
    have same := D.same_side a b hs ht eq pos
    obtain ⟨y,n,r⟩ := D.endpoint a
    have k := b.hx
    rw [← same,r,Finset.mem_insert,Finset.mem_singleton] at k
    rw [trace,trace,← same,D.half n r] at eq
    have ne : D.vertex a.x ≠ D.vertex y := D.injective.ne n
    rcases k with x|x
    · rw [x,D.half n r] at eq
      have eq' := parameter ne eq
      exact ⟨by linarith,fun _ => x.symm,fun _ => same⟩
    · rw [x,D.half n.symm (r.trans (Finset.pair_comm _ _)),reverse (D.vertex y)] at eq
      have eq' := parameter ne eq
      exact ⟨by linarith [hs.2,ht.2],fun h => False.elim (by linarith [ht.2]),fun _ => same⟩
  · rintro ⟨rfl,x,y⟩
    unfold trace mix
    rw [Realization.positive_label D.vertex (sub_nonneg.mpr hs.2) (fun h => x (sub_pos.mp h)),
      Realization.positive_label D.midpoint hs.1 y]

theorem fill_edge (f : F) (p : R3) (h : Terminal (D.face f) (D.center f) p) :
    ∃ a : Flag ends sides, a.f = f ∧ ∃ t ∈ Icc (0:ℝ) 1, trace D.vertex D.midpoint a t = p := by
  have fail := (D.terminal h.1).mp h
  unfold Exclusive at fail
  push Not at fail
  obtain ⟨g,hg,n⟩ := fail
  obtain ⟨e,he,x,y,ne,r,t,ht,eq⟩ := D.touched f g n.symm p h.1 hg
  rcases le_total t (1/2) with lo|hi
  · let a : Flag ends sides := ⟨x,e,f,by rw [r]; simp,he⟩
    refine ⟨a,rfl,2*t,⟨by linarith [ht.1],by linarith⟩,?_⟩
    change mix (D.vertex x) (D.midpoint e) (2*t) = p
    rw [D.half ne r,show 2*t/2 = t by ring,eq]
  · let b : Flag ends sides := ⟨y,e,f,by rw [r]; simp,he⟩
    refine ⟨b,rfl,2*(1-t),⟨by linarith [ht.2],by linarith⟩,?_⟩
    change mix (D.vertex y) (D.midpoint e) (2*(1-t)) = p
    rw [D.half ne.symm (r.trans (Finset.pair_comm _ _)),show 2*(1-t)/2 = 1-t by ring,← reverse,eq]

def chart : Chart ends sides (⋃ f, D.face f) :=
  Realization.chart {
    face := D.face
    vertex := D.vertex
    middle := D.midpoint
    center := D.center
    convex := D.convex
    compact := D.compact
    within := D.within
    flags := D.exists_flag
    boundary := D.side_boundary
    other := fun f g ne _ hp hq => (D.terminal hp).mpr fun ex => ne (ex g hq).symm
    all := D.fill_edge
    sides_eq := D.trace_eq }

end Drawing
end SurfaceExact
