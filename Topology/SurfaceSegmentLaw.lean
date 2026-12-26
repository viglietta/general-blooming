import SurfaceSegmentCoords

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical
set_option maxHeartbeats 600000

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}
  {P I J : Finset E} {S : Finset V}

theorem Saturated.same (sat : Saturated ends P S I) (two : ∀ e, (ends e).card = 2)
    {a b : Flag ends sides} (ha : a.x ∈ S) (hb : b.x ∈ S)
    (he : a.e = b.e) (p : a.e ∈ P) (i : a.e ∉ I) : a.x = b.x := by
  by_contra ne
  have eq := pair_of_mem (two a.e) a.hx (show b.x ∈ ends a.e by rw [he]; exact b.hx) ne
  apply i
  apply sat.full _ p
  rw [eq]
  intro v hv
  rcases Finset.mem_insert.mp hv with e | e
  · exact e.symm ▸ ha
  exact (Finset.mem_singleton.mp e).symm ▸ hb

theorem seg_inj (c : Chart ends sides W) (P I : Finset E) (a : Flag ends sides) :
    Function.Injective (c.seg P I a) := fun _ _ eq =>
  along_parameter rfl ((c.eq _ _ _ _ (along_valid _ _ _ _).1 (along_valid _ _ _ _).1).mp eq).1

theorem seg_head (c : Chart ends sides W) (P I : Finset E) (a b : Flag ends sides) :
    c.seg P I a 0 = c.seg P I b 0 ↔ a.corner b := by
  rw [seg, seg, c.eq _ _ _ _ (along_valid _ _ _ _).1 (along_valid _ _ _ _).1,
    along_zero, along_zero]
  norm_num [Flag.corner]

theorem seg_test (c : Chart ends sides W) (two : ∀ e, (ends e).card = 2)
    (sat : Saturated ends P S I) (ij : I ⊆ J) (jp : J ⊆ P)
    {a b : Flag ends sides} (ha : a.x ∈ S) (hb : b.x ∈ S) (ne : a ≠ b)
    {s t : DiskI} (eq : c.seg P J a s = c.seg P J b t) :
    (s = 0 ∧ t = 0 ∧ a.corner b) ∨
    (s = 1 ∧ t = 1 ∧ Flag.across I a b ∧ (a.e ∈ J → a.e ∈ I)) := by
  have raw := (c.eq _ _ _ _ (along_valid _ _ _ _).1 (along_valid _ _ _ _).1).mp eq
  by_cases zero : s = 0
  · have zt : t = 0 := by
      by_contra h
      have pos := along_edge (P := P) (I := J) (a := b) h
      rw [← raw.1, zero, along_zero] at pos
      exact lt_irrefl _ pos
    subst s t
    exact .inl ⟨rfl, rfl, (c.seg_head _ _ _ _).mp eq⟩
  have edge := raw.2.2.1 (along_edge zero)
  obtain rfl := along_parameter edge raw.1
  have high := s.property.2
  have last : s = 1 := by
    by_contra out
    have lt : s.val < 1 := lt_of_le_of_ne high (fun e => out (Subtype.ext e))
    by_cases j : a.e ∈ J
    · have x : 0 < (along P J a s).1 := by
        simp only [along, jp j, j, ite_true]
        linarith
      have f : 0 < (along P J a s).2.2 := by
        simp only [along, jp j, j, ite_true]
        norm_num
      exact ne (Flag.ext (raw.2.1 x) edge (raw.2.2.2 f))
    have f : 0 < (along P J a s).2.2 := by
      by_cases p : a.e ∈ P
      · simp only [along, p, j, ite_true, ite_false]
        exact lt_min (by norm_num) (by linarith)
      simp only [along, p, ite_false]
      linarith
    have x : a.x = b.x := by
      by_cases p : a.e ∈ P
      · exact sat.same two ha hb edge p (fun m => j (ij m))
      exact raw.2.1 (by simp only [along, p, ite_false]; norm_num)
    exact ne (Flag.ext x edge (raw.2.2.2 f))
  subst s
  right
  refine ⟨rfl, rfl, ?_⟩
  by_cases j : a.e ∈ J
  · have f := raw.2.2.2 (by rw [along_one jp, ite_eq_left j]; norm_num)
    have pick : a.e ∈ I := by
      by_contra h
      exact ne (Flag.ext (sat.same two ha hb edge (jp j) h) edge f)
    exact ⟨⟨edge, .inl ⟨pick,f⟩⟩, fun _ => pick⟩
  have miss : a.e ∉ I := fun h => j (ij h)
  have x : a.x = b.x := by
    by_cases p : a.e ∈ P
    · exact sat.same two ha hb edge p miss
    exact raw.2.1 (by simp only [along, p, ite_false]; norm_num)
  exact ⟨⟨edge, .inr ⟨miss,x⟩⟩, fun h => False.elim (j h)⟩

theorem seg_last (c : Chart ends sides W) (ij : I ⊆ J) (jp : J ⊆ P)
    {a b : Flag ends sides} (ab : Flag.across I a b) (ok : a.e ∈ J → a.e ∈ I) :
    c.seg P J a 1 = c.seg P J b 1 := by
  rw [seg, seg, c.eq _ _ _ _ (along_valid _ _ _ _).1 (along_valid _ _ _ _).1,
    along_one jp, along_one jp, ← ab.1]
  rcases ab.2 with ⟨i, f⟩ | ⟨i, x⟩
  · rw [ite_eq_left (ij i)]
    exact ⟨rfl, fun h => False.elim (lt_irrefl _ h), fun _ => rfl, fun _ => f⟩
  · rw [ite_eq_right (show a.e ∉ J from fun j => i (ok j))]
    refine ⟨rfl, fun _ => x, fun _ => rfl, ?_⟩
    split <;> intro h <;> exact False.elim (lt_irrefl _ h)

theorem segments (c : Chart ends sides W) (two : ∀ e, (ends e).card = 2)
    (sat : Saturated ends P S I) (ij : I ⊆ J) (jp : J ⊆ P)
    (link : Flag ends sides → Prop)
    (match_link : ∀ a, a.x ∈ S → (link a ↔ (a.e ∈ J → a.e ∈ I))) :
    Segments S I (c.seg P J) link := by
  refine ⟨fun a _ => (c.continuous a).comp (along_cont _ _ a), fun a _ => c.seg_inj _ _ a, ?_⟩
  intro a b ha hb ne s t
  rw [match_link a ha]
  constructor
  · exact c.seg_test two sat ij jp ha hb ne
  rintro (⟨rfl, rfl, ab⟩ | ⟨rfl, rfl, ab, ok⟩)
  · exact (c.seg_head _ _ _ _).mpr ab
  · exact c.seg_last ij jp ab ok

end SurfaceExact.Chart
end
