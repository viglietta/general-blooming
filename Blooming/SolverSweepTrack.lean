import SolverSweepLimit

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology
variable {X : Type} [MetricSpace X]

structure Track (K : Set X) (t : X → ℝ) where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  σ : ℝ → X
  sec : Section K t (Icc lo hi) σ
  reg : lo < hi → Regular K t (Ioo lo hi)

namespace Track
noncomputable section
variable {K : Set X} {t : X → ℝ} (u : Track K t) {x y : X}

def levels := if u.lo < u.hi then Ioo u.lo u.hi else {u.lo}
def core := sat K t u.levels u.σ
def piece := closure u.core
def edge (b : Bool) := if b then u.hi else u.lo
def port (b : Bool) := u.σ (u.edge b)

theorem level_closure : closure u.levels = Icc u.lo u.hi := by
  unfold levels
  split
  · rename_i h
    exact closure_Ioo h.ne
  · rename_i h
    simp [le_antisymm u.le (not_lt.mp h)]

theorem level_sub : u.levels ⊆ Icc u.lo u.hi :=
  u.level_closure ▸ (subset_closure (s:=u.levels))

theorem level_conn : IsConnected u.levels := by
  unfold levels
  split
  · rename_i h
    exact isConnected_Ioo h
  · exact isConnected_singleton

theorem inside : Section K t u.levels u.σ :=
  ⟨u.sec.cont.mono u.level_sub,fun a ha => u.sec.mem a (u.level_sub ha)⟩

theorem core_conn : IsConnected u.core := u.inside.connected u.level_conn

theorem core_sub : u.core ⊆ K := fun _ h => (sat_sub _ _ _ _ h).1

theorem piece_sub (comp : IsCompact K) : u.piece ⊆ K :=
  closure_minimal u.core_sub comp.isClosed

theorem piece_conn : IsConnected u.piece := u.core_conn.closure

theorem level_of_piece (comp : IsCompact K) (cont : ContinuousOn t K) (h : x ∈ u.piece) :
    t x ∈ Icc u.lo u.hi := by
  rw [← u.level_closure]
  exact ((cont x (u.piece_sub comp h)).mono u.core_sub).mem_closure h (fun _ m => m.1)

theorem end_mem (b : Bool) : u.edge b ∈ Icc u.lo u.hi := by
  cases b <;> simp [edge,u.le]

theorem port_mem (b : Bool) : u.port b ∈ fiber K t (u.edge b) :=
  u.sec.mem _ (u.end_mem b)

theorem endpoint (comp : IsCompact K) (cont : ContinuousOn t K) (b : Bool) :
    u.port b ∈ u.piece :=
  (u.inside.endpoint comp cont (u.level_closure.symm ▸ u.end_mem b)
    ((u.sec.cont _ (u.end_mem b)).mono u.level_sub).tendsto).1

theorem endpoint_part (comp : IsCompact K) (cont : ContinuousOn t K) (b : Bool)
    (h : x ∈ u.piece) (eq : t x = u.edge b) :
    x ∈ connectedComponentIn (fiber K t (u.edge b)) (u.port b) :=
  u.inside.endpoint_component comp cont (u.level_closure.symm ▸ u.end_mem b)
    ((u.sec.cont _ (u.end_mem b)).mono u.level_sub).tendsto h eq

theorem mem_core (comp : IsCompact K) (cont : ContinuousOn t K)
    (h : x ∈ u.piece) (a : t x ∈ u.levels) : x ∈ u.core :=
  ⟨a,u.inside.endpoint_component comp cont (subset_closure a)
    (u.inside.cont _ a).tendsto h rfl⟩

theorem component (hx : x ∈ u.core) :
    connectedComponentIn (slab K t u.levels) x = u.core := by
  change connectedComponentIn (slab K t u.levels) x = sat K t u.levels u.σ
  unfold core at hx
  by_cases lt : u.lo < u.hi
  · have reg : Regular K t u.levels := by simpa [levels,lt] using u.reg lt
    exact reg.component u.level_conn u.inside hx
  · have eq : u.levels = {u.lo} := ite_eq_right lt
    rw [eq] at hx ⊢
    have e : t x = u.lo := hx.1
    have mem : x ∈ part K t u.σ u.lo := e ▸ hx.2
    have same : slab K t {u.lo} = fiber K t u.lo := rfl
    rw [same,← connectedComponentIn_eq mem]
    exact Subset.antisymm (part_sat (mem_singleton _)) (fun y h =>
      (show t y = u.lo from h.1) ▸ h.2)

def single (t : X → ℝ) (hx : x ∈ K) : Track K t :=
  ⟨t x,t x,le_rfl,fun _ => x,
    ⟨continuousOn_const,fun _ h => ⟨hx,le_antisymm h.1 h.2⟩⟩,
    fun h => False.elim (lt_irrefl _ h)⟩

theorem single_mem (t : X → ℝ) (hx : x ∈ K) : x ∈ (single t hx).piece :=
  subset_closure (show x ∈ (single t hx).core from
    ⟨by simp [levels,single],mem_connectedComponentIn (show x ∈ fiber K t (t x) from ⟨hx,rfl⟩)⟩)

theorem single_cover (hx : x ∈ K) (hy : y ∈ connectedComponentIn (fiber K t (t x)) x) :
    y ∈ (single t hx).piece := by
  have a : t x ∈ (single t hx).levels := by simp [levels,single]
  exact subset_closure (part_sat (σ:=(single t hx).σ) a hy)

end
#print axioms component
#print axioms endpoint_part
end Track
end FiniteDrawing.FiniteZero.Sweep
