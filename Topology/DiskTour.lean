import DiskChain

noncomputable section
namespace SurfaceExact.Segments
open SurfaceExact.Flag

variable {V E F X : Type} [TopologicalSpace X] {ends : E → Finset V} {sides : E → Finset F}
  {S : Finset V} {I : Finset E} {seg : Flag ends sides → DiskI → X}
  {a b : Flag ends sides} {l : List (Pair ends sides)}
  [Fintype V] [Fintype E] [Fintype F]

theorem arc (h : Segments S I seg (fun p => p ≠ a ∧ p ≠ b))
    (H : Atlas ends sides) (t : Tour S I a b l) :
    DiskArc (segmentSet S seg) (seg a 1) (seg b 1) := by
  cases l with
  | nil => exact (by simpa [vertices] using t.first : False).elim
  | cons p l =>
    have e : p.1 = a := Option.some.inj t.first
    subst a
    rw [pieces_cover seg t]
    exact h.walk H p l t.last t.corners t.edges t.nodup (fun u => (t.cover u).mp)
      (fun _ _ ne ne' => ⟨ne,ne'⟩) (fun _ _ _ _ h => h.1 rfl)

theorem rim (h : Segments S I seg (fun _ => True)) (H : Atlas ends sides)
    (t : Tour S I a b l) (ne : a ≠ b) (ab : across I a b) :
    ∃ J K, DiskRim (segmentSet S seg) J K := by
  rcases l with _|⟨p,l⟩
  · exact (by simpa [vertices] using t.first : False).elim
  have e : p.1 = a := Option.some.inj t.first
  subst a
  have c := t.corners p (List.mem_cons_self ..)
  rcases l with _|⟨q,l⟩
  · have z : p.2 = b := Option.some.inj t.last
    subst b
    exact (ne (Flag.ext c.1 ab.1 c.2)).elim
  have nd : (p.1 :: p.2 :: vertices (q :: l)).Nodup := t.nodup
  obtain ⟨n₁,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨n₂,nd''⟩ := List.nodup_cons.mp nd'
  obtain ⟨n₁₂,n₁'⟩ := not_or.mp (mt List.mem_cons.mpr n₁)
  have nc : p.1 ≠ p.2 := n₁₂
  obtain ⟨⟨nq,pq⟩,es⟩ := List.isChain_cons_cons.mp t.edges
  have aa : p.1.x ∈ S := (t.cover _).mp (List.mem_cons_self ..)
  have bb : p.2.x ∈ S := (t.cover _).mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have ac (u) (hu : u ∈ vertices (q :: l)) : u.x ∈ S :=
    (t.cover _).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
  have la : (vertices (q :: l)).getLast? = some b := t.last
  have ls : b ∈ vertices (q :: l) := by
    obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp la
    rw [e]
    simp
  have rest := h.walk H q l la (fun u m => t.corners _ (List.mem_cons_of_mem _ m))
    es nd'' ac (fun _ _ _ _ => trivial) (no_other (link := fun _ => True) H nq.symm pq.symm n₂)
  rw [← h.along_join bb (ac _ (List.mem_cons_self ..)) nq pq trivial,
    ← h.along_join aa (ac _ ls) ne ab trivial] at rest
  rw [pieces_cover seg t,pieces_cons]
  apply (h.band aa bb nc c).rim rest.reverse
  rintro x mem ⟨u,mu,xu⟩
  have n₁u : p.1 ≠ u := fun e => n₁' (e.symm ▸ mu)
  have n₂u : p.2 ≠ u := fun e => n₂ (e.symm ▸ mu)
  rcases mem with x₁|x₂
  · exact Or.inl (h.cross_only H aa (ac _ mu) nc c n₁u n₂u x₁ xu).1
  · exact Or.inr (h.cross_only H bb (ac _ mu) nc.symm c.symm n₂u n₁u x₂ xu).1

end SurfaceExact.Segments
