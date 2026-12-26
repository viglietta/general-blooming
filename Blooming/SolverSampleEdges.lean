import SolverSampleShoulder
import SolverSamplePages

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin hiding stop
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {n i : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ}
    {j : Cut n} {p : Pt} {q : V}

def edge (r : ℝ) (i : ℕ) : Set Pt := {coords (vertex C d r i),coords (vertex C d r (i+1))}

theorem edge_stations (h : i < n) : edge C d r i ⊆ stations C d r := by
  rintro z (rfl|e)
  · exact ⟨i,h.le,rfl⟩
  exact ⟨i+1,h,e⟩

theorem page_stations (j : Cut n) : vertices (page C d r j) ⊆ stations C d r := by
  obtain ⟨u,v,w⟩ := order j
  rintro z (rfl|rfl|e)
  · exact ⟨tip j,v.le.trans w,rfl⟩
  · exact ⟨start j,(u.trans v).le.trans w,rfl⟩
  exact ⟨stop j,w,e⟩

theorem hub_stations (q : V) : crown C d r q ⊆ insert (coords q) (stations C d r) := by
  rintro z (rfl|rfl|e)
  · exact .inr ⟨0,Nat.zero_le _,rfl⟩
  · exact .inr (has_foot C d r)
  exact .inl e

theorem page_hub (s : 0 < r) (w : beyond C d r q)
    (u : p ∈ convexHull ℝ (vertices (page C d r j)))
    (v : p ∈ convexHull ℝ (crown C d r q)) :
    p ∈ convexHull ℝ (vertices (page C d r j) ∩ crown C d r q) := by
  refine intersect (chord_linear C d (r:=r) (i:=0) (j:=n)) ?_ ?_ u v
  · intro z hz
    obtain ⟨k,l,rfl⟩ := page_stations C d j hz
    rcases (Nat.zero_le k).eq_or_lt with e|e
    · rw [← e]
      exact ⟨(first_zero C d).ge,fun _ => .inl rfl⟩
    rcases l.eq_or_lt with g|g
    · rw [g]
      exact ⟨(last_zero C d).ge,fun _ => .inr (.inl rfl)⟩
    have a := inner C d s e g le_rfl
    exact ⟨a.le,fun b => (a.ne' b).elim⟩
  rintro z (rfl|rfl|e)
  · exact (first_zero C d).le
  · exact (last_zero C d).le
  rw [show z = coords q from e]
  exact (back C d s w (long_chain C) le_rfl).le

theorem edge_contact (s : 0 < r) (h : i < n) (w : beyond C d r q)
    {t : Set Pt} (cap : t ⊆ insert (coords q) (stations C d r))
    (u : p ∈ convexHull ℝ t) (v : p ∈ convexHull ℝ (edge C d r i)) :
    p ∈ convexHull ℝ (t ∩ edge C d r i) := by
  refine intersect (negative (chord_linear C d (r:=r) (i:=i) (j:=i+1))) ?_ ?_ u v
  · intro z hz
    rcases cap hz with e|⟨k,l,rfl⟩
    · rw [e]
      have a := neg_pos.mpr (back C d s w (Nat.lt_succ_self i) h)
      exact ⟨a.le,fun b => (a.ne' b).elim⟩
    exact outer_closed C d s (Nat.lt_succ_self i) h l (by omega)
      (t:=edge C d r i) (.inl rfl) (.inr rfl)
  rintro z (rfl|e)
  · exact neg_nonpos.mpr (first_zero C d).ge
  rw [show z = coords (vertex C d r (i+1)) from e]
  exact neg_nonpos.mpr (last_zero C d).ge

#print axioms page_hub
#print axioms edge_contact

end Deck
end TriangleTree.FanSample
