import SurfaceMates

noncomputable section
namespace SurfaceExact.Atlas
open scoped Classical
open Flag

set_option maxHeartbeats 650000

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    {ends : E → Finset V} {sides : E → Finset F}
    {S : Finset V} {I : Finset E} (H : Atlas ends sides)

structure Run (S : Finset V) (I : Finset E) (a z : Flag ends sides)
    (l : List (Pair ends sides)) : Prop where
  distinct : a ≠ z
  first : (vertices l).head? = some a
  last : (vertices l).getLast? = some z
  corners : ∀ p ∈ l, corner p.1 p.2
  edges : l.IsChain (chain I)
  nodup : (vertices l).Nodup
  active : ∀ p ∈ vertices l, p.x ∈ S
  closed : ∀ p ∈ vertices l, H.turn.next p ∈ vertices l
  joined : ∀ p ∈ vertices l, p ≠ a → p ≠ z →
    (H.cross I).next p ∈ vertices l ∧ (H.cross I).next p ≠ z

namespace Run
variable {H} {a z b : Flag ends sides} {l : List (Pair ends sides)}

theorem start (H : Atlas ends sides) (I : Finset E) (ha : a.x ∈ S) :
    H.Run S I a (H.turn.next a) [(a, H.turn.next a)] := by
  have c := H.turn.pair a
  have ne := H.turn.ne a
  refine ⟨ne, rfl, rfl, ?_, .singleton _, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact c
  · simp [vertices, ne]
  · intro p hp
    change p ∈ [a, H.turn.next a] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · rwa [← c.1]
  · intro p hp
    change p ∈ [a, H.turn.next a] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [vertices, H.turn.back]
  · intro p hp ne₁ ne₂
    simp [vertices, ne₁, ne₂] at hp

theorem left_mem (r : H.Run S I a z l) : a ∈ vertices l := by
  obtain ⟨w, eq⟩ := List.head?_eq_some_iff.mp r.first
  rw [eq]
  simp

theorem right_mem (r : H.Run S I a z l) : z ∈ vertices l := by
  obtain ⟨w, eq⟩ := List.getLast?_eq_some_iff.mp r.last
  rw [eq]
  simp

theorem extend (r : H.Run S I a z l) (g : Grown ends S I)
    (next : (H.cross I).next z ≠ a) :
    ∃ w l', H.Run S I a w l' ∧ (vertices l).length < (vertices l').length := by
  let u := (H.cross I).next z
  let v := H.turn.next u
  have ne : z ≠ u := (H.cross I).ne z
  have uv : u ≠ v := H.turn.ne u
  have back : (H.cross I).next u = z := (H.cross I).back _
  have clearU : u ∉ vertices l := fun m => (r.joined u m next ne.symm).2 back
  have clearV : v ∉ vertices l := by
    intro m
    have t : H.turn.next (H.turn.next u) ∈ vertices l := r.closed v m
    rw [H.turn.back] at t
    exact clearU t
  have memU : u.x ∈ S := by
    have h : across I z u := (H.cross I).pair _
    rcases h.2 with ⟨i, _⟩ | ⟨_, eq⟩
    · exact g.covered (h.1 ▸ i) u.hx
    · exact eq ▸ r.active z r.right_mem
  have memV : v.x ∈ S := (H.turn.pair u).1 ▸ memU
  let l' := l ++ [(u, v)]
  have veq : vertices l' = vertices l ++ [u, v] := by
    rw [show l' = _ from rfl, vertices, List.flatMap_append]
    rfl
  have mem (p : Flag ends sides) : p ∈ vertices l' ↔ p ∈ vertices l ∨ p = u ∨ p = v := by
    rw [veq]
    simp
  refine ⟨v, l', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun eq => clearV (eq ▸ r.left_mem)
  · rw [veq, List.head?_append, r.first]
    rfl
  · rw [veq, List.getLast?_append]
    rfl
  · intro p hp
    rcases List.mem_append.mp hp with m | m
    · exact r.corners p m
    · rw [List.mem_singleton.mp m]
      exact H.turn.pair _
  · apply r.edges.append (.singleton _)
    intro p hp q hq
    have eq : p.2 = z := by
      have e := r.last
      obtain ⟨w, h⟩ := List.getLast?_eq_some_iff.mp (show l.getLast? = some p from hp)
      rw [h, vertices, List.flatMap_append, List.getLast?_append] at e
      exact Option.some.inj e
    have e : q = (u,v) := (Option.some.inj (show some (u,v) = some q from hq)).symm
    subst q
    rw [chain, eq]
    exact ⟨ne, (H.cross I).pair _⟩
  · rw [veq, List.nodup_append]
    refine ⟨r.nodup, by simp [uv], ?_⟩
    intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact fun eq => clearU (eq ▸ hp)
    · exact fun eq => clearV (eq ▸ hp)
  · intro p hp
    rcases (mem _).mp hp with w | hp | hp
    · exact r.active _ w
    · exact hp.symm ▸ memU
    · exact hp.symm ▸ memV
  · intro p hp
    apply (mem _).mpr
    rcases (mem _).mp hp with w | hp | hp
    · exact .inl (r.closed _ w)
    · exact .inr (.inr (congrArg _ hp))
    · rw [hp]
      exact .inr (.inl (H.turn.back _))
  · intro p hp pa pv
    rcases (mem _).mp hp with w | hp | hp
    · by_cases eq : p = z
      · rw [eq]
        exact ⟨(mem _).mpr (.inr (.inl rfl)), uv⟩
      have k := (r.joined p w pa eq).1
      exact ⟨(mem _).mpr (.inl k), fun eq => clearV (eq ▸ k)⟩
    · rw [hp, back]
      exact ⟨(mem _).mpr (.inl r.right_mem), fun eq => clearV (eq ▸ r.right_mem)⟩
    · exact False.elim (pv hp)
  · rw [veq]
    simp

theorem finish (r : H.Run S I a z l) (g : Grown ends S I)
    (endpt : (H.cross I).next z = a) : Tour S I a z l := by
  have fix (p : Flag ends sides) (m : p ∈ vertices l) : (H.cross I).next p ∈ vertices l := by
    by_cases pa : p = a
    · rw [pa, ← endpt, (H.cross I).back]
      exact r.right_mem
    by_cases pz : p = z
    · rw [pz, endpt]
      exact r.left_mem
    exact (r.joined p m pa pz).1
  have one (p q : Flag ends sides) (h : step I p q) (m : p ∈ vertices l) : q ∈ vertices l := by
    rcases h with corner | edge
    · rcases H.turn.unique _ _ corner with eq | eq
      · exact eq.symm ▸ m
      · exact eq.symm ▸ r.closed _ m
    · rcases (H.cross I).unique _ _ edge with eq | eq
      · exact eq.symm ▸ m
      · exact eq.symm ▸ fix _ m
  refine ⟨r.first, r.last, r.corners, r.edges, r.nodup, ?_⟩
  intro p
  refine ⟨r.active p, ?_⟩
  intro hx
  apply H.contour g (fun q => q ∈ vertices l) _ (r.active a r.left_mem) hx r.left_mem
  intro u v h
  exact ⟨one u v h, one v u (h.imp (fun c => c.symm) (fun e => e.symm))⟩

end Run

include H

theorem tour (g : Grown ends S I) {a b : Flag ends sides} (ha : a.x ∈ S)
    (ne : a ≠ b) (ab : across I a b) : ∃ l, Tour S I a b l := by
  suffices ∀ n : ℕ, ∀ z l, H.Run S I a z l →
      Fintype.card (Flag ends sides) ≤ (vertices l).length + n → ∃ l, Tour S I a b l from
    this (Fintype.card (Flag ends sides)) _ _ (Run.start H I ha) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z l r h
    by_cases close : (H.cross I).next z = a
    · have eq := ((H.cross I).unique _ _ ab).resolve_left ne.symm
      rw [← close, (H.cross I).back] at eq
      exact ⟨l, eq.symm ▸ r.finish g close⟩
    obtain ⟨w, l', next, longer⟩ := r.extend g close
    have bound := next.nodup.length_le_card
    exact ih (n-1) (by omega) _ _ next (by omega)

end SurfaceExact.Atlas
end
