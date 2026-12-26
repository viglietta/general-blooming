import ShellNetExact

namespace SaddleShell
noncomputable section
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {i : ι} {m n : Option ι} {R P : Point}

theorem Model.other_side {D : Set Point} (M : Model D μ) (j : Fin (M.n+1))
    (h : OnSide M.K j P.1 P.2.1 P.2.2) :
    ∃ k, ∀ l, j ≠ l → OnSide M.K l P.1 P.2.1 P.2.2 → l = k := by
  obtain ⟨s,hs,he⟩ := M.on_edge j h
  have hh : ∀ l, j ≠ l → OnSide M.K l P.1 P.2.1 P.2.2 → M.A.endpoint j l s := by
    intro l hne hl
    apply M.A.edge_meets M.F hne hs h.1.1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun Z : Point => Z.2.1) he
    change P.2.1 = (M.A.edge j s P.2.2).2.1 at h2
    rw [← h1,← h2]
    exact hl.2
  by_cases h0 : s = 0
  · refine ⟨M.A.left j,fun l hl hm => ?_⟩
    rcases hh l hl hm with ⟨he',_⟩|⟨_,h1⟩
    · exact he'
    · linarith
  · refine ⟨M.A.right j,fun l hl hm => ?_⟩
    exact ((hh l hl hm).resolve_left (fun h => h0 h.2)).1

namespace Cuts
variable (C : Cuts F)

open Classical in
def sideId (F : Family H μ) (m : Option ι) (j : Fin ((F.panel m).n+1)) : Id F :=
  if h : F.joinedSide m j then rootId else ⟨m,.side j h⟩

theorem candidates (a : C.Mark m) (he : (F.panel m).physical a.pos = R)
    {d : Id F} (hd : C.Lies R d) (hm : d.1 = m) :
    d = baseId F m a.pos.2.2 ∨ ∃ j, ¬ F.joinedSide m j ∧
      OnSide (F.panel m).K j a.pos.1 a.pos.2.1 a.pos.2.2 ∧ d = sideId F m j := by
  rcases d with ⟨n,k⟩
  change n = m at hm
  subst n
  obtain ⟨b,hb,hB⟩ := hd
  have hpos : b.pos = a.pos := (F.panel m).physical_inj (hB.trans he.symm)
  cases k with
  | front =>
    have hz : a.pos.2.2 = 0 := by rw [← hpos]; exact hb.2
    exact .inl (by simp [baseId,hz])
  | rear =>
    have hz : a.pos.2.2 = 1 := by rw [← hpos]; exact hb.2
    exact .inl (by simp [baseId,hz])
  | side j hj =>
    exact .inr ⟨j,hj,by rw [← hpos]; exact hb.1,by simp [sideId,hj]⟩

theorem one_panel (a : C.Mark m) (he : (F.panel m).physical a.pos = R) :
    ∃ x y z, ∀ d : Id F, C.Lies R d → d.1 = m → d = x ∨ d = y ∨ d = z := by
  by_cases h : ∃ j, OnSide (F.panel m).K j a.pos.1 a.pos.2.1 a.pos.2.2
  · obtain ⟨j,hj⟩ := h
    obtain ⟨k,hk⟩ := (F.panel m).other_side j (P := a.pos) hj
    refine ⟨baseId F m a.pos.2.2,sideId F m j,sideId F m k,?_⟩
    intro d hd hm
    rcases C.candidates a he hd hm with hh|⟨l,_,hl,hh⟩
    · exact .inl hh
    by_cases h' : j = l
    · exact .inr (.inl (h' ▸ hh))
    exact .inr (.inr (hh.trans (congrArg (sideId F m) (hk _ h' hl))))
  · refine ⟨baseId F m a.pos.2.2,rootId,rootId,?_⟩
    intro d hd hm
    rcases C.candidates a he hd hm with hh|⟨j,_,hj,_⟩
    · exact .inl hh
    exact (h ⟨j,hj⟩).elim

theorem joined_pair (a : C.Mark m) (he : (F.panel m).physical a.pos = R)
    (j : Fin ((F.panel m).n+1)) (hj : F.joinedSide m j)
    (hs : OnSide (F.panel m).K j a.pos.1 a.pos.2.1 a.pos.2.2) :
    ∃ x y, ∀ d : Id F, C.Lies R d → d.1 = m → d = x ∨ d = y := by
  obtain ⟨k,hk⟩ := (F.panel m).other_side j (P := a.pos) hs
  refine ⟨baseId F m a.pos.2.2,sideId F m k,?_⟩
  intro d hd hm
  rcases C.candidates a he hd hm with hh|⟨l,hne,hl,hh⟩
  · exact .inl hh
  have h' : j ≠ l := by intro h; subst l; contradiction
  exact .inr (hh.trans (congrArg (sideId F m) (hk _ h' hl)))

theorem only_leaf (a : C.Mark (some i)) (he : (F.panel (some i)).physical a.pos = R)
    (d : Id F) (hd : C.Lies R d) : d.1 = none ∨ d.1 = some i := by
  rcases d with ⟨_|j,k⟩
  · exact .inl rfl
  by_cases hh : i = j
  · subst j; exact .inr rfl
  obtain ⟨b,_,hb⟩ := hd
  exact (F.disjoint_cells (i := i) (j := j) (P := a.pos) (Q := b.pos) hh
    a.exterior.1 b.exterior.1 (he.trans hb.symm)).elim

theorem four_labels (R : Point) :
    ∃ x y z w, ∀ d : Id F, C.Lies R d → d = x ∨ d = y ∨ d = z ∨ d = w := by
  by_cases hr : ∃ a : C.Mark none, (F.panel none).physical a.pos = R
  · obtain ⟨a,ha⟩ := hr
    by_cases hl : ∃ i, ∃ b : C.Mark (some i), (F.panel (some i)).physical b.pos = R
    · obtain ⟨i,b,hb⟩ := hl
      obtain ⟨h1,h2,_⟩ := F.contact_data (P := a.pos) (Q := b.pos) (i := i)
        a.exterior.1 b.exterior.1 (ha.trans hb.symm)
      obtain ⟨x,y,hu⟩ := C.joined_pair a ha (F.root i) ⟨i,rfl⟩ h1
      obtain ⟨z,w,hv⟩ := C.joined_pair b hb (F.blade i) rfl h2
      refine ⟨x,y,z,w,?_⟩
      intro d hd
      rcases C.only_leaf b hb d hd with hm|hm
      · rcases hu d hd hm with h|h
        · exact .inl h
        · exact .inr (.inl h)
      exact .inr (.inr (hv d hd hm))
    · obtain ⟨x,y,z,hu⟩ := C.one_panel a ha
      refine ⟨x,y,z,z,?_⟩
      intro d hd
      have hm : d.1 = none := by
        rcases d with ⟨_|i,k⟩
        · rfl
        obtain ⟨b,_,he⟩ := hd
        exact (hl ⟨i,b,he⟩).elim
      simp only [or_self]
      exact hu d hd hm
  · by_cases hl : ∃ i, ∃ b : C.Mark (some i), (F.panel (some i)).physical b.pos = R
    · obtain ⟨i,b,hb⟩ := hl
      obtain ⟨x,y,z,hu⟩ := C.one_panel b hb
      refine ⟨x,y,z,z,?_⟩
      intro d hd
      rcases C.only_leaf b hb d hd with hm|hm
      · rcases d with ⟨m,k⟩
        change m = none at hm
        subst m
        obtain ⟨a,_,ha⟩ := hd
        exact (hr ⟨a,ha⟩).elim
      simp only [or_self]
      exact hu d hd hm
    · refine ⟨rootId,rootId,rootId,rootId,?_⟩
      rintro ⟨_|i,k⟩ ⟨a,_,he⟩
      · exact (hr ⟨a,he⟩).elim
      · exact (hl ⟨i,a,he⟩).elim

theorem degree_four (R : Point) :
    {d : Id F | C.Lies R d}.Finite ∧ {d : Id F | C.Lies R d}.ncard ≤ 4 := by
  obtain ⟨a,b,c,d,h⟩ := C.four_labels R
  have hsub : {e : Id F | C.Lies R e} ⊆ ({a,b,c,d} : Set (Id F)) := fun e he => h e he
  have hfin : ({a,b,c,d} : Set (Id F)).Finite :=
    (((finite_singleton d).insert c).insert b).insert a
  refine ⟨hfin.subset hsub,(ncard_le_ncard hsub hfin).trans ?_⟩
  have h1 := ncard_insert_le a ({b,c,d} : Set (Id F))
  have h2 := ncard_insert_le b ({c,d} : Set (Id F))
  have h3 := ncard_insert_le c ({d} : Set (Id F))
  rw [ncard_singleton] at h3
  omega

end Cuts
end
end SaddleShell
