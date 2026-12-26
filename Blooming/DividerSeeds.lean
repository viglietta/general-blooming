import DividerMaterial

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open scoped Classical

variable {J : Type} {r : ℝ} (D : Strip r J)

def admissible (P : Point) : Prop :=
  P = D.joint (1/2) ∨ P = D.joint (-(1/2)) ∨
    ∃ j ∈ D.active, ∃ x, D.l j ≤ x ∧ x ≤ D.b j ∧ P = D.dot j x

structure Cut where
  G : Finset Point
  count : G.card ≤ cost D.active.card
  front : D.joint (1/2) ∈ G
  back : D.joint (-(1/2)) ∈ G
  original : ∀ x ∈ G, D.admissible x
  capture : ∀ j ∈ D.active, ∀ P, D.Strike j P → P ∈ interior (convexHull ℝ (G : Set Point))

theorem ends_ordered (j : J) : D.l j ≤ D.b j := by
  unfold l b GuardChord.left GuardChord.right
  have := (D.band j).ordered
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (pow_pos D.small.pos _).le) _

theorem core_size (S : Finset J) : (D.core S).card ≤ 2+2*S.card := by
  have t : (S.biUnion D.pair).card ≤ S.card*2 := by
    have z : ∀ j ∈ S, (D.pair j).card ≤ 2 :=
      fun j _ => (Finset.card_insert_le _ _).trans (by simp)
    apply (Finset.card_biUnion_le).trans
    simpa using Finset.sum_le_sum z
  apply (Finset.card_insert_le _ _).trans
  have h := Finset.card_insert_le (D.joint (-(1/2))) (S.biUnion D.pair)
  omega

theorem core_admissible {S : Finset J} (sub : S ⊆ D.active) {P} (hp : P ∈ D.core S) :
    D.admissible P := by
  simp only [core,Finset.mem_insert,Finset.mem_biUnion,pair,Finset.mem_singleton] at hp
  rcases hp with h|h|⟨j,hj,h|h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j,sub hj,_,le_rfl,D.ends_ordered j,h⟩)
  · exact .inr (.inr ⟨j,sub hj,_,D.ends_ordered j,le_rfl,h⟩)

theorem capture_core {S : Finset J} {G : Finset Point} (sub : D.core S ⊆ G)
    {j : J} (hj : j ∈ S) {P} (h : D.Strike j P) :
    P ∈ interior (convexHull ℝ (G : Set Point)) := by
  apply D.pair_inside (j:=j) (G:=G) _ _ _ h <;> apply sub
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j,hj,by simp [pair]⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j,hj,by simp [pair]⟩))
  · exact Finset.mem_insert_self _ _

theorem single_admissible {j : J} (hj : j ∈ D.active) (sh : D.short j) {x}
    (dist : |x-(D.site j+r^24*(D.band j).lo)| ≤ r^26) : D.admissible (D.dot j x) := by
  refine .inr (.inr ⟨j,hj,x,?_,?_,rfl⟩)
  · unfold l GuardChord.left
    linarith only [abs_le.mp dist,seed_width D.small]
  · unfold b GuardChord.right
    rw [← sh.2]
    linarith only [abs_le.mp dist,seed_width D.small]

theorem compressed (h : 5 < D.active.card) {j k : J} (hj : j ∈ D.active) (hk : k ∈ D.active)
    (sj : D.short j) (sk : D.short k) (gap : D.site j + 1 ≤ D.site k) : Nonempty D.Cut := by
  let S := (D.active.erase j).erase k
  have ne : k ≠ j := by rintro rfl; linarith
  have eq : S.card = D.active.card - 2 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne,hk⟩),Finset.card_erase_of_mem hj]
    omega
  let G := insert (D.one j) (insert (D.two k) (D.core S))
  have sub : D.core S ⊆ G := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have front : D.joint (1/2) ∈ G := sub (Finset.mem_insert_self _ _)
  refine ⟨⟨G,?_,front,sub (by simp [core]),?_,?_⟩⟩
  · have c := D.core_size S
    have e := Finset.card_insert_le (D.two k) (D.core S)
    have g : G.card ≤ (insert (D.two k) (D.core S)).card+1 := Finset.card_insert_le _ _
    unfold cost
    split <;> try split
    all_goals omega
  · intro P hp
    simp only [G,Finset.mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · exact D.single_admissible hj sj (early_distance D.small _ _)
    · exact D.single_admissible hk sk (late_distance D.small _ _)
    exact D.core_admissible ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hp
  · intro m hm P strike
    by_cases e : m = j ∨ m = k
    · apply D.short_inside sj sk gap (G:=G) (by simp [G]) (by simp [G]) front
      rcases e with rfl|rfl
      · exact .inl strike
      · exact .inr strike
    push Not at e
    exact D.capture_core sub (Finset.mem_erase.mpr ⟨e.2,Finset.mem_erase.mpr ⟨e.1,hm⟩⟩) strike

theorem make : Nonempty D.Cut := by
  by_cases h : D.active.card ≤ 5
  · refine ⟨⟨D.core D.active,?_,by simp [core],by simp [core],
      fun _ hp => D.core_admissible (Finset.Subset.refl _) hp,
      fun _ hj _ hit => D.capture_core (Finset.Subset.refl _) hj hit⟩⟩
    have pos := Finset.card_pos.mpr D.live
    simpa [cost,h,pos.ne'] using D.core_size D.active
  have big := lt_of_not_ge h
  obtain ⟨j,hj,k,hk,ne,sj,sk⟩ := (fits_cost D.budget).2.2 big
  rcases D.sep j k ne with g|g
  · exact D.compressed big hj hk sj sk g
  · exact D.compressed big hk hj sk sj g

theorem Cut.full {D : Strip r J} (K : D.Cut) :
    (interior (convexHull ℝ (K.G : Set Point))).Nonempty := by
  obtain ⟨j,hj⟩ := D.live
  obtain ⟨P,h⟩ := D.exists_hit hj
  exact ⟨P,K.capture j hj P h⟩

#print axioms make
#print axioms Cut.full
end FreeNet.Distributed.Twelve.Strip
