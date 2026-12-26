import SphereLiftBase

noncomputable section
namespace SurfaceExact.BitCover

variable {X ι Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {C : BitCover X ι}
    {f g : Y → X} {b c : ι → Y → Bool}

private def locus (C : BitCover X ι) (f g : Y → X) (b c : ι → Y → Bool) (z : Bool) : Set Y :=
  {y | ∃ i, f y ∈ C.U i ∧ g y ∈ C.U i ∧ (b i y ^^ c i y) = z}

private theorem locus_open (u : C.Solves f b) (v : C.Solves g c) (z : Bool) :
    IsOpen (locus C f g b c z) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨i,hf,hg,eq⟩
  refine ⟨_,?_,(u.1 i (b i y)).inter (v.1 i (c i y)),⟨⟨hf,rfl⟩,hg,rfl⟩⟩
  rintro w ⟨⟨hw,hb⟩,hw',hc⟩
  exact ⟨i,hw,hw',by rw [hb,hc,eq]⟩

private theorem xor_swap {p q s t : Bool} (h : (p ^^ q) = (s ^^ t)) :
    (p ^^ s) = (q ^^ t) := by
  cases p <;> cases q <;> cases s <;> cases t <;> simp_all

private theorem locus_eq (u : C.Solves f b) (v : C.Solves g c) {y : Y} {z t : Bool}
    (hy : y ∈ locus C f g b c z) (hw : y ∈ locus C f g b c t) : z = t := by
  obtain ⟨i,hi,hj,rfl⟩ := hy
  obtain ⟨j,ki,kj,rfl⟩ := hw
  exact xor_swap ((u.2 i j y hi ki).trans (v.2 i j y hj kj).symm)

theorem same_shift (u : C.Solves f b) (v : C.Solves g c) {S : Set Y}
    (conn : IsPreconnected S) (eq : ∀ y ∈ S, f y = g y) :
    ∃ z : Bool, ∀ y ∈ S, ∀ i, f y ∈ C.U i → (b i y ^^ c i y) = z := by
  by_cases hz : (S ∩ locus C f g b c false).Nonempty
  · have sub : S ⊆ locus C f g b c false ∪ locus C f g b c true := by
      intro y hy
      obtain ⟨i,hi⟩ := C.cover (f y)
      have h : y ∈ locus C f g b c (b i y ^^ c i y) := ⟨i,hi,eq y hy ▸ hi,rfl⟩
      cases e : (b i y ^^ c i y)
      · exact Or.inl (e ▸ h)
      · exact Or.inr (e ▸ h)
    have dis : Disjoint (locus C f g b c false) (locus C f g b c true) :=
      Set.disjoint_left.mpr fun _ hy hw => Bool.false_ne_true (locus_eq u v hy hw)
    have all := conn.subset_left_of_subset_union (locus_open u v false) (locus_open u v true)
      dis sub hz
    exact ⟨false,fun y hy i hi => locus_eq u v ⟨i,hi,eq y hy ▸ hi,rfl⟩ (all hy)⟩
  · refine ⟨true,?_⟩
    intro y hy i hi
    cases e : (b i y ^^ c i y)
    · exact (hz ⟨y,hy,i,hi,eq y hy ▸ hi,e⟩).elim
    · rfl

theorem halves {h : Y → X} {z : Y → ℝ} (cz : Continuous z)
    (conn : IsPreconnected {y | z y = 0})
    (top : ∀ y, 0 ≤ z y → f y = h y) (bot : ∀ y, z y ≤ 0 → g y = h y)
    (u : C.HasBits f) (v : C.HasBits g) : C.HasBits h := by
  obtain ⟨b,u⟩ := u
  obtain ⟨c,v⟩ := v
  obtain ⟨d,hd⟩ := same_shift u v conn (fun y hy =>
    (top y (le_of_eq (Eq.symm hy))).trans (bot y (le_of_eq hy)).symm)
  let a := fun i y => if 0 ≤ z y then b i y else d ^^ c i y
  have up (i : ι) (y : Y) (hy : 0 ≤ z y) : a i y = b i y := ite_eq_left hy
  have down (i : ι) (y : Y) (hy : z y ≤ 0) (hi : h y ∈ C.U i) :
      a i y = (d ^^ c i y) := by
    rcases hy.eq_or_lt with e|e
    · have t := hd y e i (by rw [top y e.ge]; exact hi)
      rw [up _ _ e.ge,← t,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    · exact ite_eq_right e.not_ge
  refine ⟨a,?_,?_⟩
  · intro i w
    let A := {y | f y ∈ C.U i ∧ b i y = w}
    let B := {y | g y ∈ C.U i ∧ c i y = (d ^^ w)}
    suffices eq : {y | h y ∈ C.U i ∧ a i y = w} =
        (A ∪ {y | z y < 0}) ∩ (B ∪ {y | 0 < z y}) by
      rw [eq]
      exact ((u.1 i w).union (isOpen_lt cz continuous_const)).inter
        ((v.1 i (d ^^ w)).union (isOpen_lt continuous_const cz))
    ext y
    constructor
    · rintro ⟨hi,ha⟩
      constructor
      · rcases lt_or_ge (z y) 0 with e|e
        · exact Or.inr e
        · rw [up i y e] at ha
          exact Or.inl ⟨by rw [top y e]; exact hi,ha⟩
      · rcases lt_or_ge 0 (z y) with e|e
        · exact Or.inr e
        · rw [down i y e hi] at ha
          exact Or.inl ⟨by rw [bot y e]; exact hi,(xor_flip _ _ _ ha).symm⟩
    · rintro ⟨ea,eb⟩
      rcases le_total 0 (z y) with hy|hy
      · obtain ⟨hi,hb⟩ := ea.resolve_right hy.not_gt
        exact ⟨by rw [← top y hy]; exact hi,(up _ _ hy).trans hb⟩
      · obtain ⟨hi,hc⟩ := eb.resolve_right hy.not_gt
        have hi' : h y ∈ C.U i := by rw [← bot y hy]; exact hi
        exact ⟨hi',(down _ _ hy hi').trans (by rw [hc,xor_cancel])⟩
  · intro i j y hi hj
    rcases le_total 0 (z y) with hy|hy
    · rw [up _ _ hy,up _ _ hy]
      rw [← top y hy] at hi hj
      exact u.2 _ _ _ hi hj
    · rw [down _ _ hy hi,down _ _ hy hj,xor_pair]
      rw [← bot y hy] at hi hj
      exact v.2 _ _ _ hi hj

end SurfaceExact.BitCover
