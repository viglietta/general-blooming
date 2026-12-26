import SurfaceReverse
import GateRim

noncomputable section
namespace SurfaceExact
open scoped Classical

theorem PolyMap.dual_core {V F : Type} [Fintype V] [Fintype F]
    {r : V → V → Prop} {u : F → V → Prop} (h : PolyMap r u) :
    AtlasCore (sides r u) (ends r) := by
  refine ⟨h.sides2, h.ends2, ?_, h.dual, h.primal, h.circular_rims, h.circular_links, ?_, ?_⟩
  · intro f x
    have e : corners (sides r u) (ends r) f x = corners (ends r) (sides r u) x f := by
      apply Finset.filter_congr
      intro e _
      exact and_comm
    rw [e]
    exact h.around x f
  · intro f
    obtain ⟨x, fx⟩ := h.everyF f
    obtain ⟨e, ex, ef⟩ := (h.incident x f).mpr fx
    exact ⟨x, e, ef, ex⟩
  · intro x
    obtain ⟨f, fx⟩ := h.everyV x
    obtain ⟨e, ex, ef⟩ := (h.incident x f).mpr fx
    exact ⟨f, e, ef, ex⟩

end SurfaceExact

namespace SurfaceExact.Polygon
open SaddleShell FiniteDrawing Relation ContinuousBlooming.Drawings.Integer
open Gate
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4500

variable {α : Type} [Fintype α] {D : Data α} {i j : α}

abbrev Node (D : Data α) := ↥(nodes D)
def incident (D : Data α) (x : Node D) (i : α) := x.val ∈ Gate.corners D i

theorem listed {x : Point} (hx : x ∈ Gate.corners D i) : x ∈ nodes D :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

theorem joined_hinge (H : Cells D) (N : Net D) (h : hinge D i j) : joint D i j := by
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp
    (show 1 < (targets D i ∩ targets D j).card from h.2)
  have lift (z : Point) (hz : z ∈ targets D i ∩ targets D j) :
      ∃ p ∈ D i, p ∈ D j ∧ p.2 = z := by
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp a
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp b
    exact ⟨p, hp, (N.pins _ _ _ hp _ hq eq.symm).1.symm ▸ hq, rfl⟩
  obtain ⟨p, pi, pj, rfl⟩ := lift x hx
  obtain ⟨q, qi, qj, rfl⟩ := lift y hy
  have nc : p.1 ≠ q.1 := by
    intro eq
    apply ne
    apply FiniteDrawing.equal
    rw [← (H.cell i).2.2.2 p pi q qi, eq]
    simp [sqDist]
  exact ⟨h.1, Finset.one_lt_card.mpr ⟨p.1, Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem _ pi, Finset.mem_image_of_mem _ pj⟩, q.1, Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem _ qi, Finset.mem_image_of_mem _ qj⟩, nc⟩⟩

namespace Cells
variable (H : Cells D)
include H

theorem common_card (h : joint D i j) : (common D i j).card = 2 := by
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (show 1 < (common D i j).card from h.2)
  rw [(H.side h hx hy ne).2, Finset.card_pair ne]

theorem count_at (i : α) :
    (Finset.univ.filter (joint D i)).card = (Gate.corners D i).card := by
  let m (j : α) (p : Point) : ℕ := if joint D i j ∧ p ∈ Gate.corners D j then 1 else 0
  have left (j : α) :
      (∑ p ∈ Gate.corners D i, m j p) = if joint D i j then 2 else 0 := by
    by_cases e : joint D i j
    · have eq : (Gate.corners D i).filter (fun p => p ∈ Gate.corners D j) = common D i j := by
        ext
        simp [common]
      rw [ite_eq_left e, ← H.common_card e, ← eq, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp [m, e]
    · simp [m, e]
  have right (p : Point) (hp : p ∈ Gate.corners D i) : (∑ j, m j p) = 2 := by
    have eq := H.closed.twice i p hp
    rw [Gate.star, Finset.card_eq_sum_ones, Finset.sum_filter] at eq
    exact eq
  have both : (Finset.univ.filter (joint D i)).card * 2 = (Gate.corners D i).card * 2 := by
    calc
      _ = ∑ j ∈ Finset.univ.filter (joint D i), (2 : ℕ) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = ∑ j, ∑ p ∈ Gate.corners D i, m j p := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun j _ => (left j).symm)
      _ = ∑ p ∈ Gate.corners D i, (2 : ℕ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl right
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  omega

theorem darts :
    Fintype.card {p : α × α // joint D p.1 p.2} = ∑ i, (Gate.corners D i).card := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← H.count_at i, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem occupied (i : α) : ∃ x : Node D, incident D x i := by
  obtain ⟨p, hp, _⟩ := (H.cell i).2.1
  have n : (Gate.corners D i).Nonempty := by
    by_contra hn
    have eq := Finset.not_nonempty_iff_eq_empty.mp hn
    have e : points D false i = ∅ := by rw [← corner_set, eq]; simp
    change p ∈ convexHull ℝ (points D false i) at hp
    rw [e, convexHull_empty] at hp
    exact hp
  obtain ⟨p, hp⟩ := n
  exact ⟨⟨p, listed hp⟩, hp⟩

theorem node_walk {x y : Node D} (hx : incident D x i) (hy : incident D y i) :
    ReflTransGen (Link (joint D) (incident D) i) x y := by
  have path := H.boundary i x.val hx y.val hy
  suffices ∀ z, ReflTransGen (Next D i) x.val z → ∀ p : Node D, p.val = z →
      ReflTransGen (Link (joint D) (incident D) i) x p from this _ path y rfl
  intro z hz
  induction hz with
  | refl =>
    intro p eq
    rw [Subtype.ext eq]
  | @tail a b _ ab ih =>
    intro p eq
    obtain ⟨j, e, ac, bc⟩ := ab
    obtain ⟨ai, aj⟩ := Finset.mem_inter.mp ac
    rw [← eq] at bc
    obtain ⟨bi, bj⟩ := Finset.mem_inter.mp bc
    let q : Node D := ⟨a, listed ai⟩
    exact (ih q rfl).tail ⟨j, e, ai, aj, bi, bj⟩

theorem incidence (L : Links D) (N : Net D) : PolyMap (joint D) (incident D) := by
  refine ⟨fun _ a => a.1 rfl, ?_, ?_, ?_, H.occupied, ?_,
    fun i _ _ hi hj => H.node_walk hi hj, ?_, ?_⟩
  · intro i j h
    exact ⟨h.1.symm, by rw [common, Finset.inter_comm]; exact h.2⟩
  · intro i j e
    obtain ⟨x, y, ne, pair⟩ := Finset.card_eq_two.mp (H.common_card e)
    have hx : x ∈ Gate.corners D i := (Finset.mem_inter.mp
      (show x ∈ common D i j by rw [pair]; simp)).1
    have hy : y ∈ Gate.corners D i := (Finset.mem_inter.mp
      (show y ∈ common D i j by rw [pair]; simp)).1
    refine ⟨⟨x, listed hx⟩, ⟨y, listed hy⟩, fun eq => ne (congrArg Subtype.val eq), ?_⟩
    intro z
    change z.val ∈ Gate.corners D i ∧ z.val ∈ Gate.corners D j ↔ _
    rw [← Finset.mem_inter, ← common, pair, Finset.mem_insert, Finset.mem_singleton]
    simp only [Subtype.ext_iff]
  · intro i x xi
    obtain ⟨j, k, ne, pair⟩ := Finset.card_eq_two.mp (H.closed.twice i x.val xi)
    refine ⟨j, k, ne, ?_⟩
    intro l
    have eq : l ∈ star D i x.val ↔ l = j ∨ l = k := by
      rw [pair, Finset.mem_insert, Finset.mem_singleton]
    simpa only [incident, Gate.star, Finset.mem_filter, Finset.mem_univ, true_and] using eq
  · intro x
    obtain ⟨i, _, xi⟩ := Finset.mem_biUnion.mp x.property
    exact ⟨i, xi⟩
  · intro x i j ix jx
    exact L i j x.val ix jx
  · intro i j
    exact ReflTransGen.mono (fun _ _ h => joined_hinge H N h) _ _ (N.connected i j)

theorem core (L : Links D) (N : Net D) :
    AtlasCore (sides (joint D) (incident D)) (ends (joint D)) :=
  (H.incidence L N).dual_core

theorem count_iff (L : Links D) (N : Net D) :
    2 * ((nodes D).card + Fintype.card α) = ∑ i, (Gate.corners D i).card + 4 ↔
    Fintype.card (Node D) + Fintype.card α = Fintype.card (Edge (joint D)) + 2 := by
  have d := (H.incidence L N).oriented_count
  rw [H.darts] at d
  rw [Fintype.card_coe]
  omega

theorem atlas (L : Links D) (N : Net D) (s : Sphere D) :
    Atlas (sides (joint D) (incident D)) (ends (joint D)) := by
  have h := H.core L N
  exact ⟨⟨h.ends2, h.sides2, h.around, h.connected, (H.count_iff L N).mp s.euler⟩,
    h.dual, h.links, h.rims, h.everyV, h.everyF⟩

end Cells

private theorem recast {V E F : Type} [Fintype V] [Fintype F] {e : E → Finset V} {s : E → Finset F}
    {a b : Fintype E} (h : @Atlas V E F _ a _ e s) : @Atlas V E F _ b _ e s := by
  rwa [Subsingleton.elim b a]

theorem legal_atlas {m : Model} {f : File} (H : Legal m f) :
    Atlas (sides (joint (Triangles.solid f)) (incident (Triangles.solid f))) (ends (joint (Triangles.solid f))) :=
  recast ((of_gate H.faces H.closed).atlas H.links H.net H.closed)

theorem welded_atlas {f : File} (H : Welded.Valid f) :
    Atlas (sides (joint (Triangles.solid f)) (incident (Triangles.solid f))) (ends (joint (Triangles.solid f))) :=
  recast ((of_welded H).atlas H.links H.net H.closed)

end SurfaceExact.Polygon
end
