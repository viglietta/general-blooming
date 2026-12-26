import SolverSweepTrack

namespace FiniteDrawing.FiniteZero.Sweep.Track
open Set SingleCut
noncomputable section
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ}
    {u v : Track K t} {x y : X}

def Aligned (u v : Track K t) :=
  (u.lo = v.lo ∧ u.hi = v.hi) ∨ u.hi ≤ v.lo ∨ v.hi ≤ u.lo

def Meet (u v : Track K t) :=
  ∃ i j : Bool, u.edge i = v.edge j ∧
    v.port j ∈ connectedComponentIn (fiber K t (u.edge i)) (u.port i)

theorem Meet.symm (h : Meet u v) : Meet v u := by
  obtain ⟨i,j,e,h⟩ := h
  refine ⟨j,i,e.symm,?_⟩
  rw [← e,← connectedComponentIn_eq h]
  exact mem_connectedComponentIn (u.port_mem i)

theorem meet_of_end (comp : IsCompact K) (cont : ContinuousOn t K)
    (hx : x ∈ u.piece) (hy : x ∈ v.piece) (i j : Bool)
    (e : t x = u.edge i) (f : t x = v.edge j) : Meet u v := by
  have eq := e.symm.trans f
  refine ⟨i,j,eq,?_⟩
  rw [connectedComponentIn_eq (u.endpoint_part comp cont i hx e),eq,
    ← connectedComponentIn_eq (v.endpoint_part comp cont j hy f)]
  exact mem_connectedComponentIn (v.port_mem j)

theorem meet_of_common (comp : IsCompact K) (cont : ContinuousOn t K)
    (align : Aligned u v) (hx : x ∈ u.piece) (hy : x ∈ v.piece) : Meet u v := by
  obtain ⟨al,ah⟩ := u.level_of_piece comp cont hx
  obtain ⟨bl,bh⟩ := v.level_of_piece comp cont hy
  rcases align with ⟨e,f⟩|lt|gt
  · by_cases lo : t x = u.lo
    · exact meet_of_end comp cont hx hy false false lo (lo.trans e)
    by_cases hi : t x = u.hi
    · exact meet_of_end comp cont hx hy true true hi (hi.trans f)
    have l : u.lo < t x := lt_of_le_of_ne al (Ne.symm lo)
    have r : t x < u.hi := lt_of_le_of_ne ah hi
    have lvl : t x ∈ u.levels := by simpa [levels,l.trans r] using And.intro l r
    have eq : u.levels = v.levels := by simp [levels,e,f]
    have h1 := u.component (u.mem_core comp cont hx lvl)
    have h2 := v.component (v.mem_core comp cont hy (eq ▸ lvl))
    rw [eq] at h1
    have same : u.piece = v.piece := congrArg closure (h1.symm.trans h2)
    have left := u.endpoint comp cont false
    have start := (u.port_mem false).2
    exact meet_of_end comp cont left (same ▸ left) false false start (start.trans e)
  · exact meet_of_end comp cont hx hy true false (le_antisymm ah (lt.trans bl))
      (le_antisymm (ah.trans lt) bl)
  · exact meet_of_end comp cont hx hy false true (le_antisymm (bh.trans gt) al)
      (le_antisymm bh (gt.trans al))

theorem inside_piece (u : Track K t) (comp : IsCompact K)
    (hx : x ∈ u.piece) (hy : y ∈ u.piece) : y ∈ connectedComponentIn K x :=
  u.piece_conn.isPreconnected.subset_connectedComponentIn hx (u.piece_sub comp) hy

theorem Meet.sound (h : Meet u v) (comp : IsCompact K) (cont : ContinuousOn t K)
    (hx : x ∈ u.piece) (hy : y ∈ v.piece) : y ∈ connectedComponentIn K x := by
  obtain ⟨i,j,_,rel⟩ := h
  have join : v.port j ∈ connectedComponentIn K (u.port i) :=
    connectedComponentIn_mono _ (show fiber K t (u.edge i) ⊆ K from fun _ h => h.1) rel
  rw [connectedComponentIn_eq (u.inside_piece comp hx (u.endpoint comp cont i)),
    connectedComponentIn_eq join]
  exact v.inside_piece comp (v.endpoint comp cont j) hy

variable {J : Type} {f : J → Track K t} {i j : J}

theorem sound (comp : IsCompact K) (cont : ContinuousOn t K)
    (r : Reach (fun a b => Meet (f a) (f b)) i j) :
    ∀ x ∈ (f i).piece, ∀ y ∈ (f j).piece, y ∈ connectedComponentIn K x := by
  induction r with
  | refl i => exact fun _ hx _ hy => (f i).inside_piece comp hx hy
  | @step i k j edge _ ih =>
    intro x hx y hy
    obtain ⟨z,hz⟩ := (f k).piece_conn.nonempty
    rw [connectedComponentIn_eq (edge.sound comp cont hx hz)]
    exact ih z hz y hy

theorem graph [Finite J] (comp : IsCompact K) (cont : ContinuousOn t K)
    (align : ∀ i j, Aligned (f i) (f j))
    (cover : ∀ z ∈ K, ∃ i, z ∈ (f i).piece)
    (hx : x ∈ (f i).piece) (hy : y ∈ (f j).piece) :
    y ∈ connectedComponentIn K x ↔ Reach (fun a b => Meet (f a) (f b)) i j := by
  refine ⟨fun m => ?_,fun r => sound comp cont r _ hx _ hy⟩
  have all : (⋃ i, (f i).piece) = K := Subset.antisymm
    (iUnion_subset (fun i => (f i).piece_sub comp)) (fun z h => mem_iUnion.mpr (cover z h))
  refine Bridge.Succinct.reach_of_preconnected all ?_ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset K x) (mem_connectedComponentIn ((f i).piece_sub comp hx)) hx m hy
  intro a b z hz near
  have h : z ∈ (f a).piece := by simpa [piece] using near
  have e := meet_of_common comp cont (align a b) h hz
  exact ⟨.single e,.single e.symm⟩

end
#print axioms graph
end FiniteDrawing.FiniteZero.Sweep.Track
