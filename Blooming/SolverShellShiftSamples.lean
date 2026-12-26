import DividerBlade

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 800000

variable {J : Type} {r : ℝ} (D : Strip r J)

def eligible := D.active.filter D.short

structure Ends where
  first : J
  last : J
  low : first ∈ D.eligible
  high : last ∈ D.eligible
  least : ∀ j ∈ D.eligible, D.site first ≤ D.site j
  greatest : ∀ j ∈ D.eligible, D.site j ≤ D.site last
  gap : D.site first + 1 ≤ D.site last

theorem ends_exist (h : 5 < D.active.card) : Nonempty D.Ends := by
  obtain ⟨j,hj,k,hk,ne,sj,sk⟩ := (fits_cost D.budget).2.2 h
  have a : j ∈ D.eligible := Finset.mem_filter.mpr ⟨hj,sj⟩
  have b : k ∈ D.eligible := Finset.mem_filter.mpr ⟨hk,sk⟩
  obtain ⟨x,hx,lo⟩ := Finset.exists_min_image D.eligible D.site ⟨j,a⟩
  obtain ⟨y,hy,hi⟩ := Finset.exists_max_image D.eligible D.site ⟨j,a⟩
  refine ⟨⟨x,y,hx,hy,lo,hi,?_⟩⟩
  rcases D.sep j k ne with g|g <;> linarith only [g,lo j a,lo k b,hi j a,hi k b]

theorem ends_unique (X Y : D.Ends) : X.first = Y.first ∧ X.last = Y.last := by
  constructor
  · by_contra ne
    rcases D.sep _ _ ne with h|h <;> linarith only [h,X.least _ Y.low,Y.least _ X.low]
  · by_contra ne
    rcases D.sep _ _ ne with h|h <;> linarith only [h,X.greatest _ Y.high,Y.greatest _ X.high]

def shortened (j k : J) := insert (D.one j)
  (insert (D.two k) (D.core ((D.active.erase j).erase k)))

def samples : Finset Point :=
  if h : 5 < D.active.card then
    let X := Classical.choice (D.ends_exist h)
    D.shortened X.first X.last
  else D.core D.active

theorem samples_big (h : 5 < D.active.card) (X : D.Ends) :
    D.samples = D.shortened X.first X.last := by
  obtain ⟨a,b⟩ := D.ends_unique (Classical.choice (D.ends_exist h)) X
  simp only [samples,dite_eq_left h,a,b]

theorem samples_small (h : D.active.card ≤ 5) : D.samples = D.core D.active := by
  rw [samples,dite_eq_right (not_lt.mpr h)]

private theorem compressed_samples (h : 5 < D.active.card) {j k : J}
    (hj : j ∈ D.active) (hk : k ∈ D.active) (sj : D.short j) (sk : D.short k)
    (gap : D.site j + 1 ≤ D.site k) : ∃ K : D.Cut, K.G = D.shortened j k := by
  let S := (D.active.erase j).erase k
  have ne : k ≠ j := by rintro rfl; linarith
  have eq : S.card = D.active.card - 2 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne,hk⟩),Finset.card_erase_of_mem hj]
    omega
  let G := insert (D.one j) (insert (D.two k) (D.core S))
  have sub : D.core S ⊆ G := fun _ w => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w)
  have front : D.joint (1/2) ∈ G := sub (Finset.mem_insert_self _ _)
  refine ⟨⟨G,?_,front,sub (by simp [core]),?_,?_⟩,rfl⟩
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

theorem sampled_cut : ∃ K : D.Cut, K.G = D.samples := by
  by_cases h : D.active.card ≤ 5
  · rw [D.samples_small h]
    refine ⟨⟨D.core D.active,?_,by simp [core],by simp [core],
      fun _ hp => D.core_admissible (Finset.Subset.refl _) hp,
      fun _ hj _ hit => D.capture_core (Finset.Subset.refl _) hj hit⟩,rfl⟩
    have pos := Finset.card_pos.mpr D.live
    simpa [cost,h,pos.ne'] using D.core_size D.active
  have big := lt_of_not_ge h
  obtain ⟨X⟩ := D.ends_exist big
  rw [D.samples_big big X]
  obtain ⟨a,b⟩ := Finset.mem_filter.mp X.low
  obtain ⟨c,d⟩ := Finset.mem_filter.mp X.high
  exact D.compressed_samples big a c b d X.gap

theorem sampled_exists : ∃ P : D.Polygon, P.G = D.samples := by
  obtain ⟨K,e⟩ := D.sampled_cut
  obtain ⟨P,hp⟩ := SaddlePolygon.Boundary.extract (g:=K.G) rfl K.full
  obtain ⟨i,a,b⟩ := P.exposed (subset_convexHull ℝ _ K.front) (subset_convexHull ℝ _ K.back)
    D.joint_ne (fun t => D.exposed (K.original _ (hp t.property)))
  exact ⟨⟨K,P,hp,i,a,b⟩,e⟩

def sampledPolygon : D.Polygon := D.sampled_exists.choose

theorem sampled_exact : D.sampledPolygon.G = D.samples := D.sampled_exists.choose_spec

theorem sampled_vertex (v : D.sampledPolygon.poly.Vertex) : v.val ∈ D.samples := by
  rw [← D.sampled_exact]
  exact D.sampledPolygon.subset v.property

#print axioms ends_unique
#print axioms sampled_exact
#print axioms sampled_vertex
end FreeNet.Distributed.Twelve.Strip
