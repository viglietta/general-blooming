import SolverSampleEdges
import SolverSampleZone

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

open Junction (track opposite image value)
variable {n i N : ℕ} {r : ℝ} {P : V} (C : Balance.Chain n) (d : Side)

theorem material (s : SaddleMount.Pair.Small r) (h : i < n) (p : Junction.onEdge C d r i P) :
    coords P ∈ convexHull ℝ (edge C d r i) := by
  obtain ⟨t,a,b,l⟩ := p
  have e := sub_pos.mpr (C.increasing (Nat.lt_succ_self i) h)
  let x := (C.time (i+1)-t)/(C.time (i+1)-C.time i)
  have u : 0 ≤ x := div_nonneg (sub_nonneg.mpr b) e.le
  have w : x ≤ 1 := (div_le_one e).mpr (sub_le_sub_left a _)
  have k : x*(C.time (i+1)-C.time i) = C.time (i+1)-t := div_mul_cancel₀ _ e.ne'
  have j : x*C.time i + (1-x)*C.time (i+1) = t := by linarith only [k]
  have eq : P = add (sm x (vertex C d r i)) (sm (1-x) (vertex C d r (i+1))) := by
    rw [vertex_eq C d s h (.inl rfl),vertex_eq C d s h (.inr rfl),hinge_mix,l,
      show x * travel r (C.time i) + (1-x) * travel r (C.time (i+1)) = travel r t by
        unfold travel; rw [← j]; ring]
  rw [eq]
  have a₀ : coords (vertex C d r i) ∈ convexHull ℝ (edge C d r i) :=
    subset_convexHull ℝ _ (.inl rfl)
  have b₀ : coords (vertex C d r (i+1)) ∈ convexHull ℝ (edge C d r i) :=
    subset_convexHull ℝ _ (.inr rfl)
  exact convex_convexHull ℝ _ a₀ b₀ u (sub_nonneg.mpr w) (by ring)

variable {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : Space r n)
    (H : Incidence F N) (T : Space r N)
    (h : i < n) {x : ℝ} {t : Set Pt}

theorem other_ne (d : Side) : d ≠ opposite d := by cases d <;> simp [opposite]

include h
theorem rest (p : Junction.Surface (track G S d) d r i P)
    (a : -(r^10) ≤ 2*x) (b : x ≤ flat d r i (value (track G S d) r i))
    (u : coords (image G S d i x P) ∈ Junction.deck G S T d H) :
    image G S d i x P = P ∧ coords P ∈ convexHull ℝ (edge (track G S d) d r i) := by
  obtain ⟨v,e⟩ := Junction.on_deck G S T d h H p a b u
  exact ⟨e,material _ d S.toSmall h v⟩

theorem same_support (p : Junction.Surface (track G S d) d r i P)
    (a : -(r^10) ≤ 2*x) (b : x ≤ flat d r i (value (track G S d) r i))
    (c : t ⊆ insert (foot (track H T (opposite d)) (opposite d) r) (stations (track G S d) d r))
    (u : coords (image G S d i x P) ∈ convexHull ℝ t) :
    image G S d i x P = P ∧ coords P ∈ convexHull ℝ (t ∩ edge (track G S d) d r i) := by
  have l : coords (image G S d i x P) ∈ Junction.deck G S T d H := by
    refine convexHull_mono ?_ u
    intro z hz
    rcases c hz with e|e
    · rw [e]; exact .inr (has_foot _ _ _)
    exact .inl e
  obtain ⟨e,w⟩ := rest d G S H T h p a b l
  rw [e] at u
  exact ⟨e,edge_contact _ d S.pos h (other d G S H T (other_ne d)) c u w⟩

theorem opposite_support (p : Junction.Surface (track G S d) d r i P)
    (a : -(r^10) ≤ 2*x) (b : x ≤ flat d r i (value (track G S d) r i))
    (c : t ⊆ insert (foot (track G S d) d r) (stations (track H T (opposite d)) (opposite d) r))
    (u : coords (image G S d i x P) ∈ convexHull ℝ t) :
    image G S d i x P = P ∧ coords P = foot (track G S d) d r ∧ coords P ∈ t := by
  have l : coords (image G S d i x P) ∈ Junction.deck G S T d H := by
    refine convexHull_mono ?_ u
    intro z hz
    rcases c hz with e|e
    · rw [e]; exact .inl (has_foot _ _ _)
    exact .inr e
  obtain ⟨e,w⟩ := rest d G S H T h p a b l
  rw [e] at u
  exact ⟨e,across d G S _ (other_ne d) (edge_stations _ d h) c w u⟩

#print axioms same_support
#print axioms opposite_support

end Deck
end TriangleTree.FanSample
