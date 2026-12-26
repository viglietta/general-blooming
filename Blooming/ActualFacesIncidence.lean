import ActualFacesSupports

noncomputable section
namespace SaddleShell.ActualFaces
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {m n : Option ι} {P Q R : Point} {C : Cuts F}

theorem change_cell [Fintype ι] (hp : P ∈ F.outside m) (hq : Q ∈ cell (F.panel n).K)
    (he : (F.panel m).physical P = (F.panel n).physical Q) : Q ∈ F.outside n := by
  have h := hp.1
  rw [← (F.panel m).local_image] at h
  rw [← (F.panel n).local_image] at hq
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := hq
  obtain rfl := (F.charts.identifies hx hy).mp he
  exact F.exposed_outside hy (F.outside_exposed hx hp)

theorem no_second_cell [Fintype ι] {l : Cuts.Label F m} (p : C.Mark m)
    (h : C.Only p.home ⟨m,l⟩) (hne : m ≠ n) (hq : Q ∈ cell (F.panel n).K)
    (he : (F.panel m).physical p.pos = (F.panel n).physical Q) : False := by
  have ho := change_cell p.exterior hq he
  obtain ⟨a,rfl⟩ := C.has_mark ho
  obtain ⟨k,hk⟩ := a.label
  exact hne (congrArg Sigma.fst (h ⟨n,k⟩ ⟨a,hk,he.symm⟩)).symm

theorem no_seam [Fintype ι] {l : Cuts.Label F m} (p : C.Mark m)
    (h : C.Only p.home ⟨m,l⟩) (j : Fin ((F.panel m).n+1)) (hj : F.joinedSide m j)
    (hs : ((F.panel m).K j).slack p.pos.1 p.pos.2.1 p.pos.2.2 = 0) : False := by
  obtain ⟨u,hu,he⟩ := (F.panel m).on_edge j (P := p.pos) ⟨p.exterior.1,hs⟩
  have hp := p.exterior.1.1
  cases m with
  | none =>
    obtain ⟨i,rfl⟩ := hj
    apply no_second_cell p h (show none ≠ some i by simp)
      ((F.panel (some i)).A.edge_on (F.panel (some i)).F (F.blade i) hu hp).1
    exact (congrArg (F.panel none).physical he).trans (F.joined i _ _).symm
  | some i =>
    change F.blade i = j at hj
    subst j
    apply no_second_cell p h (show some i ≠ none by simp)
      ((F.panel none).A.edge_on (F.panel none).F (F.root i) hu hp).1
    exact (congrArg (F.panel (some i)).physical he).trans (F.joined i _ _)

theorem only_strict [Fintype ι] {l : Cuts.Label F m} (hp : R ∈ C.polygon ⟨m,l⟩)
    (ho : C.Only R ⟨m,l⟩) : Strict (test (F.panel m)) (code l) R := by
  obtain ⟨p,_,rfl⟩ := hp
  intro j hj
  rw [test_at]
  apply lt_of_le_of_ne ((cell_iff _ _).mp p.exterior.1 j)
  intro he
  apply hj
  have h : ∀ k : Cuts.Label F m, gap (F.panel m) (code k) p.pos = 0 → code k = code l := by
    intro k hk
    have eq : (⟨m,k⟩ : Cuts.Id F) = ⟨m,l⟩ :=
      ho _ ((C.lies_iff k).mpr ⟨p.pos,(local_iff k p.pos).mpr ⟨hk,p.exterior.1⟩,rfl⟩)
    exact congrArg code (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
  rcases j with _|(_|k)
  · exact h .front he.symm
  · exact h .rear he.symm
  · by_cases hk : F.joinedSide m k
    · exact (no_seam p ho k hk he.symm).elim
    exact h (.side k hk) he.symm

theorem no_join_active {l : Cuts.Label F m} {j : Fin ((F.panel m).n+1)}
    (hs : Strict (test (F.panel m)) (code l) ((F.panel m).physical P))
    (hj : F.joinedSide m j) (he : ((F.panel m).K j).slack P.1 P.2.1 P.2.2 = 0) :
    False := by
  have ne : some (some j) ≠ code l := by
    cases l with
    | front | rear => simp [code]
    | side k hk =>
      intro h
      have e : j = k := Option.some.inj (Option.some.inj h)
      exact hk (e ▸ hj)
  have ht := hs _ ne
  rw [test_at] at ht
  exact ht.ne' he

theorem strict_only {l : Cuts.Label F m} (hp : R ∈ C.polygon ⟨m,l⟩)
    (hs : Strict (test (F.panel m)) (code l) R) : C.Only R ⟨m,l⟩ := by
  rintro ⟨n,k⟩ hq
  by_cases he : m = n
  · subst n
    have e : code k = code l := by
      by_contra hn
      exact (hs _ hn).ne' ((system C k R).mp hq).1
    exact congrArg (Sigma.mk m) (code_inj e)
  obtain ⟨a,_,rfl⟩ := hp
  obtain ⟨b,_,hb⟩ := hq
  cases m with
  | none =>
    cases n with
    | none => contradiction
    | some i =>
      have e := (F.contact_data a.exterior.1 b.exterior.1 hb.symm).1.2
      exact (no_join_active (j := F.root i) hs ⟨i,rfl⟩ e).elim
  | some i =>
    cases n with
    | none =>
      have e := (F.contact_data b.exterior.1 a.exterior.1 hb).2.1.2
      exact (no_join_active (j := F.blade i) hs rfl e).elim
    | some j =>
      exact (F.disjoint_cells (fun h => he (congrArg some h))
        a.exterior.1 b.exterior.1 hb.symm).elim

theorem only_iff [Fintype ι] {d : Cuts.Id F} (hp : R ∈ C.polygon d) :
    C.Only R d ↔ R ∈ relativeInterior (C.polygon d) := by
  obtain ⟨m,l⟩ := d
  rw [relative_test C l hp]
  exact ⟨only_strict hp,strict_only hp⟩

#print axioms only_iff
end SaddleShell.ActualFaces
