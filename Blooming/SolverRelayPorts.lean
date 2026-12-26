import SolverRelay

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
open Param Param.Address Param.Flexible
open SourceSpace (Bits)
noncomputable section

variable {r : Query} (e : SweepData r)

theorem trace_number (i : Tracks e) :
    trace e (Controller.value (number e i).val) =
      node BandChoice.point BandChoice.point_mem e.atlas r.compact r.start r.goal i := by
  have eq := encode_injective e BandChoice.point BandChoice.point_mem
    (recovered e _ (available e i))
  unfold trace
  simp only [number] at eq ⊢
  rw [eq]

def slot (i : Tracks e) (b : Bool) := tip (number e i) b

theorem slot_point (i : Tracks e) (b : Bool) : anchor e (slot e i b) =
    (node BandChoice.point BandChoice.point_mem e.atlas r.compact r.start r.goal i).port b := by
  rw [anchor,slot,body_tip,side_tip,trace_number]

theorem slot_ok (i : Tracks e) (b : Bool) : allowed e (slot e i b) :=
  available e i

theorem start : anchor e (tip e.source false) = r.src :=
  slot_point e (.inl false) false

theorem goal : anchor e (tip e.target false) = r.dst :=
  slot_point e (.inl true) false

theorem across (u : Arc r) (a b : Bool) : JoinedIn (surface r) (u.port a) (u.port b) := by
  have c : ContinuousOn (altitude r) (surface r) :=
    (SectionTerms.degree r.n r.h).continuous.continuousOn
  have l := u.endpoint r.compact c a
  have h := u.endpoint r.compact c b
  have sub := u.piece_sub r.compact
  have hit := u.piece_conn.isPreconnected.subset_connectedComponentIn l sub h
  rw [connectedComponentIn_eq_image (sub l)] at hit
  obtain ⟨v,hv,eq⟩ := hit
  rw [← eq]
  exact (zero_join (SectionTerms.degree _ _) ⟨_,sub l⟩ v).mp hv

theorem same {i j : Bits (e.w+1)} (h : body i = body j) :
    JoinedIn (surface r) (anchor e i) (anchor e j) := by
  rw [anchor,anchor,h]
  exact across _ _ _

#print axioms start
#print axioms goal
#print axioms same
end
end Bridge.Workspace.Relay
