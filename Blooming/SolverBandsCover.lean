import SolverBands

namespace FiniteDrawing.FiniteZero.Sweep
open Thom Set Filter Topology
noncomputable section
variable {q : Poly} {X : Type} [MetricSpace X] {K : Set X} {h : X → ℝ}

theorem RegularAway.extreme (reg : RegularAway K h q) (nz : q ≠ 0)
    {x : X} (hx : x ∈ K) (best : IsMinOn h K x ∨ IsMaxOn h K x) :
    q.eval (h x) = 0 := by
  by_contra ne
  have good : {v | q.eval v = 0}ᶜ ∈ 𝓝 (h x) :=
    (Band.roots nz).1.isClosed.isOpen_compl.mem_nhds ne
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  have regular := reg a b (hab.1.trans hab.2) (fun _ hv => sub hv)
  have nearby := regular.localOpen (h x) hab x ⟨hx,rfl⟩ 1 one_pos
  obtain ⟨l,r,lr,hit⟩ := mem_nhds_iff_exists_Ioo_subset.mp nearby
  rcases best with low|high
  · obtain ⟨v,lv,lt⟩ := exists_between lr.1
    obtain ⟨y,⟨hy,eq⟩,_⟩ := hit (show v ∈ Ioo l r from ⟨lv,lt.trans lr.2⟩)
    exact (not_le.mpr lt) ((low hy).trans_eq eq)
  · obtain ⟨v,gt,vr⟩ := exists_between lr.2
    obtain ⟨y,⟨hy,eq⟩,_⟩ := hit (show v ∈ Ioo l r from ⟨lr.1.trans gt,vr⟩)
    exact (not_le.mpr gt) (eq.symm.trans_le (high hy))

theorem Band.cover (nz : q ≠ 0) (comp : IsCompact K) (cont : ContinuousOn h K)
    (reg : RegularAway K h q) {x : X} (hx : x ∈ K) :
    ∃ b : Band q, h x ∈ b.levels := by
  obtain ⟨l,hl,low⟩ := comp.exists_isMinOn ⟨x,hx⟩ cont
  obtain ⟨r,hr,high⟩ := comp.exists_isMaxOn ⟨x,hx⟩ cont
  exact Band.bracket nz (reg.extreme nz hl (.inl low)) (reg.extreme nz hr (.inr high))
    (low hx) (high hx)

theorem Band.regular (b : Band q) (reg : RegularAway K h q) {v : ℝ} (hv : v ∈ b.levels) :
    Regular K h b.levels ∨ b.levels = {v} := by
  by_cases lt : b.lo < b.hi
  · left
    rw [Band.levels,ite_eq_left lt]
    exact reg _ _ lt b.clear
  · right
    have eq : b.levels = {b.lo} := ite_eq_right lt
    rw [eq,mem_singleton_iff] at hv
    exact hv.symm ▸ eq

end
#print axioms Band.cover
end FiniteDrawing.FiniteZero.Sweep
