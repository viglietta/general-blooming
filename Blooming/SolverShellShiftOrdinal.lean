import PolygonBoundaryLabels

noncomputable section
namespace SaddlePolygon.Boundary.Outline
variable {K : Set Point} (P : Outline K) (i : P.Vertex)
set_option maxHeartbeats 300000

def ordinal (j : P.Vertex) : ℕ := ((P.labels i).symm j).val

theorem ordinal_inj : Function.Injective (P.ordinal i) :=
  fun _ _ h => (P.labels i).symm.injective (Fin.ext h)

theorem ordinal_at (j : P.Index i) : P.ordinal i (P.labels i j) = j.val := by
  simp only [ordinal,Equiv.symm_apply_apply]

theorem ordinal_base : P.ordinal i i = 0 := P.ordinal_at i 0

theorem ordinal_pos {j : P.Vertex} (h : j ≠ i) : 0 < P.ordinal i j :=
  Nat.pos_of_ne_zero fun e => h (P.ordinal_inj i (e.trans (P.ordinal_base i).symm))

private theorem iterate_away {k : ℕ} (h : 0 < k) (u : k < P.n i + 1) :
    P.next^[k] i ≠ i := by
  have z := P.ordinal_at i ⟨k,u⟩
  change P.ordinal i (P.next^[k] i) = k at z
  intro e
  rw [e,P.ordinal_base] at z
  exact h.ne z

private theorem iterate_order {a b : ℕ} (ha : 0 < a) (h : a < b)
    (hb : b < P.n i + 1) : P.before i (P.next^[a] i) (P.next^[b] i) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have p := P.iterate_away i (k:=b) (by omega) (by omega)
    have t := P.iterate_away i (k:=b+1) (by omega) hb
    rw [Function.iterate_succ_apply'] at t
    have u : P.before i (P.next^[b] i) (P.next (P.next^[b] i)) := by
      unfold before
      rw [cycle]
      exact (P.edge_next _).support i p t
    rw [Function.iterate_succ_apply']
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
    · exact e.symm ▸ u
    exact P.tr i _ _ _ (ih e (by omega)) u

private theorem position_order {j k : P.Vertex} (j₀ : j ≠ i)
    (lt : P.ordinal i j < P.ordinal i k) : P.before i j k := by
  have a := P.ordinal_pos i j₀
  obtain ⟨x,rfl⟩ := (P.labels i).surjective j
  obtain ⟨y,rfl⟩ := (P.labels i).surjective k
  rw [P.ordinal_at] at a
  rw [P.ordinal_at,P.ordinal_at] at lt
  exact P.iterate_order i a lt y.isLt

theorem ordinal_order {j k : P.Vertex} (j₀ : j ≠ i) (k₀ : k ≠ i) :
    P.ordinal i j < P.ordinal i k ↔ P.before i j k := by
  refine ⟨P.position_order i j₀,fun h => ?_⟩
  rcases lt_trichotomy (P.ordinal i j) (P.ordinal i k) with e|e|e
  · exact e
  · exact (P.irr i j ((P.ordinal_inj i e).symm ▸ h : P.before i j j)).elim
  exact (P.irr i j (P.tr i _ _ _ h (P.position_order i k₀ e))).elim

#print axioms ordinal_order
end SaddlePolygon.Boundary.Outline
