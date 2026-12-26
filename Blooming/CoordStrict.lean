import CornerJoin

namespace JoinedIn

variable {X : Type*} [TopologicalSpace X] [T1Space X] {a b : X} {S : Set X}

theorem insert_iff_positive (hb : b ∈ S) :
    JoinedIn (insert a S) a b ↔ ∃ p : Path a b, ∀ t, 0 < t.val → p t ∈ S := by
  constructor
  · rintro ⟨p,hp⟩
    by_cases ha : a ∈ S
    · exact ⟨p, fun t _ => (Set.insert_subset ha (Set.Subset.refl S)) (hp t)⟩
    let A := unitInterval ∩ (p.extend ⁻¹' {a})
    have hc : IsCompact A :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage p.continuous_extend)
    obtain ⟨w,hw,last⟩ := hc.exists_isGreatest ⟨0,by simp [A]⟩
    have eq : p.extend w = a := hw.2
    have lt : w < 1 := by
      refine lt_of_le_of_ne hw.1.2 ?_
      rintro rfl
      exact ha ((p.extend_one.symm.trans eq) ▸ hb)
    let f := fun t : unitInterval => w + (1-w)*t.val
    have f0 : f 0 = w := by simp [f]
    have f1 : f 1 = 1 := by simp [f]
    refine ⟨⟨⟨fun t => p.extend (f t),p.continuous_extend.comp (by unfold f; fun_prop)⟩,
      by simpa only [f0] using eq, by simp only [f1,p.extend_one]⟩,?_⟩
    intro t ht
    have h : w < f t := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr lt) ht)
    have hi : f t ∈ unitInterval :=
      ⟨hw.1.1.trans h.le, by
        unfold f
        linarith [mul_le_of_le_one_right (sub_nonneg.mpr lt.le) t.property.2]⟩
    change p.extend (f t) ∈ S
    have mem : p.extend (f t) ∈ insert a S := by rw [p.extend_apply hi]; exact hp _
    rcases Set.mem_insert_iff.mp mem with e|m
    · exact (h.not_ge (last (show f t ∈ A from ⟨hi,e⟩))).elim
    · exact m
  · rintro ⟨p,hp⟩
    refine ⟨p,fun t => ?_⟩
    rcases t.property.1.eq_or_lt with z|h
    · have e : t = 0 := Subtype.ext z.symm
      simp [e]
    · exact Set.mem_insert_of_mem _ (hp t h)

#print axioms insert_iff_positive
end JoinedIn
