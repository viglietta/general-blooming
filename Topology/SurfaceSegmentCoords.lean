import SurfaceZone

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical
set_option maxHeartbeats 650000

variable {V E F X : Type} [TopologicalSpace X]
  {ends : E → Finset V} {sides : E → Finset F} {W : Set X}
  {P I J : Finset E} {S : Finset V}

theorem along_valid (P I : Finset E) (a : Flag ends sides) (t : DiskI) :
    valid (along P I a t) ∧ rimAt P I a (along P I a t) := by
  have lo := t.property.1
  have hi := t.property.2
  by_cases p : a.e ∈ P
  · by_cases i : a.e ∈ I
    · simp only [valid, rimAt, along, p, i, ite_true, true_or]
      exact ⟨⟨by linarith, by linarith, by norm_num, by ring⟩, trivial⟩
    simp only [valid, rimAt, along, p, i, ite_true, ite_false]
    by_cases ht : t.val ≤ 1/2
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ 1/2-t.val),
        min_eq_left (by linarith : (1:ℝ)/2 ≤ 1-t.val)]
      exact ⟨⟨by linarith, lo, by norm_num, by ring⟩, Or.inl rfl⟩
    rw [max_eq_right (by linarith : (1:ℝ)/2-t.val ≤ 0),
      min_eq_right (by linarith : 1-t.val ≤ (1:ℝ)/2)]
    exact ⟨⟨le_rfl, lo, by linarith, by ring⟩, Or.inr ⟨id, rfl, by linarith⟩⟩
  simp only [valid, rimAt, along, p, ite_false]
  exact ⟨⟨by norm_num, by linarith, by linarith, by ring⟩, trivial⟩

theorem along_onto (a : Flag ends sides) {u : R3} (hu : valid u) (hr : rimAt P I a u) :
    ∃ t, along P I a t = u := by
  obtain ⟨x,y,z⟩ := u
  change 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 at hu
  obtain ⟨hx,hy,hz,h⟩ := hu
  by_cases p : a.e ∈ P
  · rw [rimAt, ite_eq_left p] at hr
    by_cases i : a.e ∈ I
    · have level : z = 1/2 := hr.resolve_right (fun t => t.1 i)
      refine ⟨⟨2*y, by constructor <;> linarith⟩, ?_⟩
      simp only [along, p, i, ite_true, Prod.mk.injEq]
      exact ⟨by linarith, by ring, level.symm⟩
    refine ⟨⟨y, hy, by linarith⟩, ?_⟩
    simp only [along, p, i, ite_true, ite_false, Prod.mk.injEq]
    rcases hr with level | ⟨_, zero, bound⟩
    · change z = 1/2 at level
      rw [max_eq_left (by linarith : (0:ℝ) ≤ 1/2-y), min_eq_left (by linarith : (1:ℝ)/2 ≤ 1-y)]
      exact ⟨by linarith, trivial, level.symm⟩
    change x = 0 at zero
    change z ≤ 1/2 at bound
    rw [max_eq_right (by linarith : (1:ℝ)/2-y ≤ 0), min_eq_right (by linarith : 1-y ≤ (1:ℝ)/2)]
    exact ⟨zero.symm, trivial, by linarith⟩
  rw [rimAt, ite_eq_right p] at hr
  change x = 1/2 at hr
  refine ⟨⟨2*y, by constructor <;> linarith⟩, ?_⟩
  simp only [along, p, ite_false, Prod.mk.injEq]
  exact ⟨hr.symm, by ring, by linarith⟩

theorem along_cont (P I : Finset E) (a : Flag ends sides) : Continuous (along P I a) := by
  unfold along
  split_ifs <;> fun_prop

theorem along_zero (P I : Finset E) (a : Flag ends sides) :
    along P I a 0 = (1/2,0,1/2) := by
  unfold along
  split_ifs <;> norm_num [max_eq_left, min_eq_left]

theorem along_one (sub : I ⊆ P) (a : Flag ends sides) :
    along P I a 1 =
      if a.e ∈ I then (0,1/2,1/2) else if a.e ∈ P then (0,1,0) else (1/2,1/2,0) := by
  by_cases i : a.e ∈ I
  · norm_num [along, i, sub i]
  by_cases p : a.e ∈ P <;> norm_num [along, p, i, max_eq_right, min_eq_right]

theorem along_parameter {a b : Flag ends sides} {s t : DiskI}
    (he : a.e = b.e) (eq : along P I a s = along P I b t) : s = t := by
  have e := congrArg (fun u : R3 => u.2.1) eq
  apply Subtype.ext
  simp only [along, he] at e
  split_ifs at e <;> dsimp only at e <;> linarith

theorem along_edge {a : Flag ends sides} {t : DiskI} (ht : t ≠ 0) :
    0 < (along P I a t).2.1 := by
  have pos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun eq => ht (Subtype.ext eq.symm))
  unfold along
  split_ifs <;> dsimp only <;> linarith

theorem rim_eq (c : Chart ends sides W) (P I : Finset E) (S : Finset V) :
    c.rim P S I = segmentSet S (c.seg P I) := by
  ext z
  constructor
  · rintro ⟨a, ha, u, hu, hr, rfl⟩
    obtain ⟨t, ht⟩ := along_onto a hu hr
    exact ⟨a, ha, t, congrArg (c.point a) ht⟩
  · rintro ⟨a, ha, t, rfl⟩
    exact ⟨a, ha, _, (along_valid P I a t).1, (along_valid P I a t).2, rfl⟩

end SurfaceExact.Chart
end
