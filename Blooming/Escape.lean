import Walls

namespace FreeNet
noncomputable section
variable {E V T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    [Finite E] [Finite V]

omit [PreconnectedSpace T] [Finite E] [Finite V] in
theorem box_closed {p : T → State E V} (hc : Continuous p) :
    IsClosed {t | ClosedBox (p t)} := by
  simp only [ClosedBox, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
     (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const))

omit [PreconnectedSpace T] in
theorem inside_open {p : T → State E V} (hc : Continuous p) :
    IsOpen {t | Interior (p t)} := by
  simp only [Interior, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const).inter
     (isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const))

omit [Finite E] [Finite V] in
theorem Interior.closed {p : State E V} (h : Interior p) : ClosedBox p :=
  ⟨fun i => (h.1 i).le, fun j => (h.2.1 j).le, fun k => (h.2.2 k).le⟩

namespace Network
variable (G : Network E V)

omit [Finite V] in

theorem escape {j₀ : V} {a : E → Bool}
    {p : T → State E V} (hc : Continuous p)
    {D U : Set T} (hd : IsClosed D) (hu : IsOpen U) (sub : U ⊆ D)
    (box : ∀ t ∈ D, ClosedBox (p t))
    (edge : ∀ t ∈ D, t ∉ U → ¬ Interior (p t))
    (ok : ∀ t ∈ D, G.avoids j₀ (p t))
    {s t : T} (hs : s ∈ D) (ha : Completes (p s).1.1 a) (ht : t ∉ U) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  classical
  let P := Relation.ReflTransGen (Flip G.legal) a
  let Q := fun b => ¬ P b
  let x : E → T → ℝ := fun i r => (p r).1.1 i
  have hx : ∀ i, Continuous (x i) := by intro i; unfold x; fun_prop
  have cover : Set.univ ⊆ (D ∩ covered x P) ∪ (Uᶜ ∪ covered x Q) := by
    intro r _
    by_cases hr : r ∈ U
    · let b := fun i => decide (0 < x i r)
      have hb : Completes (fun i => x i r) b := by
        intro i
        exact ⟨fun hp => by simp [b,hp], fun hn => by simp [b,hn.not_gt]⟩
      by_cases h : P b
      · exact .inl ⟨sub hr,b,h,hb⟩
      · exact .inr (.inr ⟨b,h,hb⟩)
    · exact .inr (.inl hr)
  obtain ⟨r,_,⟨hr,b,hb,cb⟩,alt⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _
      (hd.inter (closed_covered x hx P)) (hu.isClosed_compl.union (closed_covered x hx Q))
      cover ⟨s,Set.mem_univ _,hs,a,Relation.ReflTransGen.refl,ha⟩
      ⟨t,Set.mem_univ _,.inl ht⟩
  have safe := G.safe_bits (ok r hr) (box r hr)
  rcases alt with outside | ⟨c,bad,cc⟩
  · have pos := exit_positive (ok r hr).1 (box r hr) (edge r hr outside)
    apply Relation.ReflTransGen.trans hb
    apply cube safe cb
    intro i
    have := pos i
    exact ⟨fun _ => rfl, fun hn => by linarith⟩
  · exact (bad (Relation.ReflTransGen.trans hb (cube safe cb cc))).elim

theorem necessity {j₀ : V} {a : E → Bool} (ha : G.legal a)
    (path : JoinedIn {r | ClosedBox r → G.avoids j₀ r} (G.start a) released) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  obtain ⟨p,hp⟩ := path
  refine G.escape (j₀ := j₀) (s := 0) (t := 1) p.continuous
    (box_closed p.continuous) (inside_open p.continuous)
    (fun _ h => Interior.closed h) (fun _ h => h) (fun _ _ h => h)
    (fun r => hp r) ?_ ?_ ?_
  · change ClosedBox (p 0)
    rw [p.source]
    exact (G.start_in _ ha).closed
  · rw [p.source]
    exact enc_done a
  · change ¬Interior (p 1)
    rw [p.target]
    intro h
    have := h.2.2 Aux.g
    norm_num [released] at this

end Network
end
end FreeNet
