import SolverRelayProfile

namespace Bridge.Workspace.Relay.Profile
open FiniteDrawing.FiniteZero Thom Sweep Set Filter Topology
open Triangular
noncomputable section
variable {X : Type} {D : Data X} {a : Live D} {F : Profile D}
    {d : Sweeps D} {u : Line a}

theorem endpoint (good : Good F.book a.val) (nz : F.Nonzero a)
    (lt : u.lo < u.hi) (fit : ∀ t ∈ Ioo u.lo u.hi, F.Fit a t (u.σ t))
    (b : Bool) (hit : admitted F.book a (u.edge b)) :
    Menu.Trace (F.book a.val.x) (u.port b) := by
  have mem := u.port_mem b
  have edge : u.port b (index a) = u.edge b := mem.2
  have pin : Menu.Pins (F.book a.val.x) (index a) (prior a.val) :=
    good.left.pins (index a)
  refine (F.sat a.val.x).trace pin mem.1.2 ?_ ?_
  · rw [edge]
    exact hit
  intro i _
  rw [edge]
  have out : u.edge b ∉ Ioo u.lo u.hi := by
    cases b <;> simp [Track.edge]
  have lim : u.edge b ∈ closure (Ioo u.lo u.hi) := by
    rw [closure_Ioo lt.ne]
    exact u.end_mem b
  have cont : Tendsto (fun t => u.σ t i) (𝓝[Ioo u.lo u.hi] (u.edge b)) (𝓝 (u.port b i)) :=
    (((continuousOn_pi.mp u.sec.cont i) _ (u.end_mem b)).mono Ioo_subset_Icc_self).tendsto
  exact LocalAxis.one_sided (nz i) out lim cont (fun t ht => fit t ht i)

theorem carry (good : Good F.book a.val) (nz : F.Nonzero a) (fine : F.Encloses a d)
    (lt : u.lo < u.hi) (fit : ∀ t ∈ Ioo u.lo u.hi, F.Fit a t (u.σ t))
    (left : admitted F.book a u.lo) (right : admitted F.book a u.hi) :
    Carries F.book d a u := by
  have cut (v) (hv : admitted F.book a v) : (d a).q.eval v = 0 :=
    fine.cut v (F.capture _ (index a) _ (good.left.pins (index a)) v hv)
  refine ⟨refine_track (z:=u.σ) lt (cut _ left) (cut _ right) u.sec.cont ?_,
    fun b => endpoint (u:=u) good nz lt fit b ?_⟩
  · intro t ht
    exact covered_at fine nz (u.sec.mem t (Ioo_subset_Icc_self ht)) (fit t ht)
  · cases b
    · exact left
    · exact right

#print axioms carry
end
end Bridge.Workspace.Relay.Profile
