import DiskArc

noncomputable section
namespace SurfaceExact.Segments
open SurfaceExact.Flag

variable {V E F X : Type} [TopologicalSpace X] {ends : E → Finset V} {sides : E → Finset F}
  {S : Finset V} {I : Finset E} {seg : Flag ends sides → DiskI → X}
  {link : Flag ends sides → Prop} {a b w : Flag ends sides}

def pieces (seg : Flag ends sides → DiskI → X) (l : List (Pair ends sides)) : Set X :=
  {x | ∃ p, p ∈ vertices l ∧ x ∈ Set.range (seg p)}

omit [TopologicalSpace X] in
theorem pieces_cons (seg : Flag ends sides → DiskI → X) (p : Pair ends sides)
    (l : List (Pair ends sides)) : pieces seg (p :: l) =
    (Set.range (seg p.1) ∪ Set.range (seg p.2)) ∪ pieces seg l := by
  ext x
  change (∃ u, u ∈ p.1 :: p.2 :: vertices l ∧ x ∈ Set.range (seg u)) ↔ _
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,Set.mem_union]
  exact or_assoc.symm

omit [TopologicalSpace X] in
theorem pieces_cover (seg : Flag ends sides → DiskI → X) {l : List (Pair ends sides)}
    (t : Tour S I a b l) : segmentSet S seg = pieces seg l := by
  ext x
  simp only [segmentSet,pieces,Set.mem_ofPred_eq,t.cover]

theorem band (h : Segments S I seg link) (ha : a.x ∈ S) (hb : b.x ∈ S)
    (ne : a ≠ b) (c : corner a b) :
    DiskArc (Set.range (seg a) ∪ Set.range (seg b)) (seg a 1) (seg b 1) := by
  have e : seg a 0 = seg b 0 := (h.eq a b ha hb ne _ _).mpr (Or.inl ⟨rfl,rfl,c⟩)
  have l : DiskArc (Set.range (seg a)) (seg a 0) (seg a 1) :=
    ⟨seg a,h.cont a ha,h.inj a ha,rfl,rfl,rfl⟩
  have r : DiskArc (Set.range (seg b)) (seg a 0) (seg b 1) :=
    ⟨seg b,h.cont b hb,h.inj b hb,e.symm,rfl,rfl⟩
  apply l.reverse.join r
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  rcases (h.eq a b ha hb ne i j).mp hj.symm with z|z
  · rw [z.1]
  · exact (ne (Flag.ext c.1 z.2.2.1.1 c.2)).elim

theorem along_join (h : Segments S I seg link) (ha : a.x ∈ S) (hb : b.x ∈ S)
    (ne : a ≠ b) (c : across I a b) (hl : link a) : seg a 1 = seg b 1 :=
  (h.eq a b ha hb ne _ _).mpr (Or.inr ⟨rfl,rfl,c,hl⟩)

variable [Fintype V] [Fintype E] [Fintype F]

theorem cross_only (h : Segments S I seg link) (H : Atlas ends sides)
    (ha : a.x ∈ S) (hw : w.x ∈ S) (ne : a ≠ b) (c : corner a b)
    (aw : a ≠ w) (bw : b ≠ w) {x : X} (h1 : x ∈ Set.range (seg a))
    (h2 : x ∈ Set.range (seg w)) : x = seg a 1 ∧ across I a w ∧ link a := by
  obtain ⟨i,rfl⟩ := h1
  obtain ⟨j,e⟩ := h2
  rcases (h.eq a w ha hw aw i j).mp e.symm with z|z
  · have b' := (H.turn.unique a _ c).resolve_left ne.symm
    have w' := (H.turn.unique a _ z.2.2).resolve_left aw.symm
    exact (bw (b'.trans w'.symm)).elim
  · exact ⟨congrArg (seg a) z.1,z.2.2⟩

omit [TopologicalSpace X] in
theorem no_other (H : Atlas ends sides) (aw : a ≠ w) (c : across I a w)
    {l : List (Pair ends sides)} (nw : w ∉ vertices l) :
    ∀ p ∈ vertices l, p ≠ a → across I a p → ¬ link a := by
  intro p hp ne ap _
  have e := ((H.cross I).unique a _ c).resolve_left aw.symm
  have e' := ((H.cross I).unique a _ ap).resolve_left ne
  exact nw ((e'.trans e.symm) ▸ hp)

theorem walk (h : Segments S I seg link) (H : Atlas ends sides)
    (p : Pair ends sides) (l : List (Pair ends sides))
    (last : (vertices (p :: l)).getLast? = some b)
    (corners : ∀ u ∈ p :: l, corner u.1 u.2)
    (edges : (p :: l).IsChain (chain I))
    (nd : (vertices (p :: l)).Nodup)
    (active : ∀ u ∈ vertices (p :: l), u.x ∈ S)
    (joined : ∀ u ∈ vertices (p :: l), u ≠ p.1 → u ≠ b → link u)
    (gap : ∀ u ∈ vertices (p :: l), u ≠ p.1 → across I p.1 u → ¬ link p.1) :
    DiskArc (pieces seg (p :: l)) (seg p.1 1) (seg b 1) := by
  induction l generalizing p with
  | nil =>
    have e : p.2 = b := Option.some.inj last
    have dne := (List.nodup_cons.mp nd).1
    have ne : p.1 ≠ p.2 := fun eq => dne (List.mem_cons.mpr (.inl eq))
    rw [pieces_cons,show pieces seg [] = ∅ from by ext; simp [pieces,vertices],
      Set.union_empty,← e]
    exact h.band (active _ (by simp [vertices])) (active _ (by simp [vertices])) ne
      (corners _ (by simp))
  | cons q l ih =>
    have ac (u) (hu : u ∈ vertices (q :: l)) : u.x ∈ S :=
      active _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    have c := corners p (List.mem_cons_self ..)
    obtain ⟨⟨nq,pq⟩,es⟩ := List.isChain_cons_cons.mp edges
    have la : (vertices (q :: l)).getLast? = some b := last
    have ls : b ∈ vertices (q :: l) := by
      obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp la
      rw [e]
      simp
    change (p.1 :: p.2 :: vertices (q :: l)).Nodup at nd
    obtain ⟨n₁,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨n₂,nd''⟩ := List.nodup_cons.mp nd'
    obtain ⟨n₁₂,n₁'⟩ := not_or.mp (mt List.mem_cons.mpr n₁)
    have ne : p.1 ≠ p.2 := n₁₂
    have aa : p.1.x ∈ S := active _ (List.mem_cons_self ..)
    have bb : p.2.x ∈ S := active _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have edge := h.along_join bb (ac _ (List.mem_cons_self ..)) nq pq
      (joined _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ne.symm
        (fun e => n₂ (e.symm ▸ ls)))
    have rest := ih q la (fun u m => corners _ (List.mem_cons_of_mem _ m)) es nd'' ac
      (fun u m _ ub => joined _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
        (fun e => n₁' (e ▸ m)) ub)
      (no_other H nq.symm pq.symm n₂)
    rw [← edge] at rest
    rw [pieces_cons]
    apply (h.band aa bb ne c).join rest
    rintro x mem ⟨u,mu,xu⟩
    have n₁u : p.1 ≠ u := fun e => n₁' (e.symm ▸ mu)
    have n₂u : p.2 ≠ u := fun e => n₂ (e.symm ▸ mu)
    rcases mem with x₁|x₂
    · obtain ⟨_,cross,lk⟩ := h.cross_only H aa (ac _ mu) ne c n₁u n₂u x₁ xu
      exact (gap _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mu)) n₁u.symm cross lk).elim
    · exact (h.cross_only H bb (ac _ mu) ne.symm c.symm n₂u n₁u x₂ xu).1

end SurfaceExact.Segments
