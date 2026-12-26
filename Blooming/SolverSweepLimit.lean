import SolverSweepSample

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology Metric
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {I : Set ℝ}
    {σ : ℝ → X} {b : ℝ} {x y : X}

theorem compact_fiber (comp : IsCompact K) (cont : ContinuousOn t K) (b : ℝ) :
    IsCompact (fiber K t b) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  have eq : fiber K t b = Subtype.val '' {z : K | t z.val = b} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩⟩
  rw [eq]
  have c : Continuous (fun z : K => t z.val) :=
    cont.comp_continuous continuous_subtypeVal (fun z => z.property)
  exact (isClosed_eq c continuous_const).isCompact.image continuous_subtypeVal

private theorem transfer_steps {r : ℝ} (pos : 0 < r)
    {S F : Set X} (hx : x ∈ F) (hy : y ∈ F) {u v : X}
    (uclose : Dist.dist u x < r/4) (vclose : Dist.dist v y < r/4)
    (near : S ⊆ thickening (r/4) F) (chain : Steps S (r/4) u v) :
    Steps F r x y := by
  let close := {a | ∃ z ∈ F, Dist.dist a z < r/4 ∧ Steps F r x z}
  have init : u ∈ close := ⟨x,hx,uclose,hx,hx,.refl _⟩
  have step (a) (_ : a ∈ S) (b) (hb : b ∈ S) (d : Dist.dist a b < r/4)
      (ok : a ∈ close) : b ∈ close := by
    obtain ⟨z,hz,dz,p⟩ := ok
    obtain ⟨w,hw,dw⟩ := mem_thickening_iff.mp (near hb)
    refine ⟨w,hw,dw,hx,hw,p.2.2.trans (.single ⟨hz,hw,?_⟩)⟩
    linarith [dist_triangle_left z b a,dist_triangle z b w]
  obtain ⟨z,hz,dz,path⟩ := chain.invariant (U:=close) step init
  refine ⟨hx,hy,path.2.2.trans (.single ⟨hz,hy,?_⟩)⟩
  linarith [dist_triangle_left z y v]

theorem component_limit (comp : IsCompact K) (cont : ContinuousOn t K)
    (hx : x ∈ fiber K t b) (hy : y ∈ fiber K t b)
    {L : Type} {l : Filter L} [l.NeBot] {a : L → ℝ} {u v : L → X}
    (ta : Tendsto a l (𝓝 b)) (tx : Tendsto u l (𝓝 x)) (ty : Tendsto v l (𝓝 y))
    (ok : ∀ᶠ i in l, v i ∈ connectedComponentIn (fiber K t (a i)) (u i)) :
    y ∈ connectedComponentIn (fiber K t b) x := by
  apply (component_iff_steps (compact_fiber comp cont b)).mpr
  intro r pos
  have q : 0 < r/4 := by linarith
  have near := fiber_near comp cont isOpen_thickening (self_subset_thickening q (fiber K t b))
  have dx : ∀ᶠ i in l, Dist.dist (u i) x < r/4 := tx (ball_mem_nhds x q)
  have dy : ∀ᶠ i in l, Dist.dist (v i) y < r/4 := ty (ball_mem_nhds y q)
  obtain ⟨i,sub,dx,dy,path⟩ := ((ta.eventually near).and (dx.and (dy.and ok))).exists
  exact transfer_steps pos hx hy dx dy sub ((component_iff_steps
    (compact_fiber comp cont (a i))).mp path (r/4) q)

theorem Section.endpoint (s : Section K t I σ) (comp : IsCompact K) (cont : ContinuousOn t K)
    (hb : b ∈ closure I) (lim : Tendsto σ (𝓝[I] b) (𝓝 x)) :
    x ∈ closure (sat K t I σ) ∧ x ∈ fiber K t b := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hb
  have near : ∀ᶠ a in 𝓝[I] b, a ∈ I := self_mem_nhdsWithin
  have hit := mem_closure_of_tendsto lim (near.mono (fun a ha => s.self ha))
  have hx : x ∈ K := closure_minimal (fun _ h => (sat_sub _ _ _ _ h).1) comp.isClosed hit
  have tx := (cont x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ lim
      (near.mono (fun a ha => (s.mem a ha).1)))
  have tb : Tendsto (t ∘ σ) (𝓝[I] b) (𝓝 b) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (near.mono (fun a ha => (s.mem a ha).2.symm))
  exact ⟨hit,hx,tendsto_nhds_unique tx tb⟩

theorem Section.endpoint_component (s : Section K t I σ)
    (comp : IsCompact K) (cont : ContinuousOn t K)
    (hb : b ∈ closure I) (lim : Tendsto σ (𝓝[I] b) (𝓝 x))
    (hy : y ∈ closure (sat K t I σ)) (eq : t y = b) :
    y ∈ connectedComponentIn (fiber K t b) x := by
  subst b
  let S := sat K t I σ
  have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  have sub : S ⊆ K := fun _ h => (sat_sub _ _ _ _ h).1
  have mem := closure_minimal sub comp.isClosed hy
  have τ : ContinuousWithinAt t S y := (cont y mem).mono sub
  have p := lim.comp (τ.tendsto_nhdsWithin (show MapsTo t S I from fun _ h => h.1))
  exact component_limit comp cont (s.endpoint comp cont hb lim).2 ⟨mem,rfl⟩
    τ.tendsto p (tendsto_id.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ z in 𝓝[S] y, z ∈ part K t σ (t z) from
      Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => h.2))

theorem Section.incidence (s : Section K t I σ) (comp : IsCompact K) (cont : ContinuousOn t K)
    (hb : b ∈ closure I) (lim : Tendsto σ (𝓝[I] b) (𝓝 x)) (y : X) :
    (closure (sat K t I σ) ∩ connectedComponentIn (fiber K t b) y).Nonempty ↔
      x ∈ connectedComponentIn (fiber K t b) y := by
  constructor
  · rintro ⟨z,hit,mem⟩
    have rel := s.endpoint_component comp cont hb lim hit ((connectedComponentIn_subset _ _ mem).2)
    rw [connectedComponentIn_eq mem,← connectedComponentIn_eq rel]
    exact mem_connectedComponentIn (s.endpoint comp cont hb lim).2
  · intro h
    exact ⟨_,(s.endpoint comp cont hb lim).1,h⟩

#print axioms Section.incidence
#print axioms component_limit
end FiniteDrawing.FiniteZero.Sweep
