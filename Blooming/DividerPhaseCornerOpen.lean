import DividerPhaseCornerEdges

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion Set
open scoped Classical
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (G : T.Physical)
  (h0 : T.Safe 0) (h1 : T.Safe 1) {d e f : X.layout.Face} {x y w : ℝ × ℝ}

theorem no_triangle (adj : X.layout.Adj d e) (a : X.layout.Adj d f)
    (b : X.layout.Adj e f) : False := by
  have step {i j} (h : X.layout.Adj i j) :
      X.layout.depth i = X.layout.depth j + 1 ∨ X.layout.depth j = X.layout.depth i + 1 :=
    h.imp X.layout.down X.layout.down
  have s := step adj
  have u := step a
  have v := step b
  omega

theorem mid_distinct {u : ℝ} (n : x ≠ y) (hu : u ∈ Ioo (0:ℝ) 1) :
    x ≠ (1-u) • x + u • y ∧ y ≠ (1-u) • x + u • y := by
  constructor
  · intro h
    have eq : u • (x-y) = 0 := by
      rw [smul_sub,sub_eq_zero]
      rw [sub_smul,one_smul] at h
      exact add_left_cancel
        (show (x - u • x) + u • x = (x - u • x) + u • y by rw [sub_add_cancel]; exact h)
    exact n (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left hu.1.ne'))
  intro h
  have eq : (1-u) • (x-y) = 0 := by
    rw [smul_sub,sub_eq_zero]
    exact add_right_cancel
      (show (1-u) • x + u • y = (1-u) • y + u • y by
        rw [← add_smul,sub_add_cancel,one_smul]; exact h.symm)
  exact n (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left (sub_pos.mpr hu.2).ne'))

include G h0 h1 in
theorem third_endpoint (adj : X.layout.Adj d e) (nf : d ≠ f) (ng : e ≠ f)
    (edge : X.patch d ∩ X.patch e = edge2 x y)
    (hw : w ∈ X.patch d ∩ X.patch e) (hit : w ∈ X.patch f) : w = x ∨ w = y := by
  have ext : Convex ℝ ((X.patch d ∩ X.patch e) \ {w}) := by
    have reassoc (S T : Set (ℝ × ℝ)) : (S ∩ T) \ {w} = S ∩ (T \ {w}) := by
      ext
      simp only [mem_sdiff,mem_inter_iff,and_assoc]
    by_cases h : X.layout.Adj d f
    · have a := (X.corner_contact G h0 h1 ng (X.no_triangle adj h) ⟨hw.2,hit⟩).1
      rw [reassoc]
      exact (X.planar_convex h1 d).inter a
    have a := (X.corner_contact G h0 h1 nf h ⟨hw.1,hit⟩).1
    rw [inter_comm,reassoc]
    exact (X.planar_convex h1 e).inter a
  rw [edge] at ext hw
  obtain ⟨u,hu,eq⟩ := hw
  by_contra! n
  have l : x ∈ edge2 x y \ {w} := ⟨⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩,n.1.symm⟩
  have r : y ∈ edge2 x y \ {w} := ⟨⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩,n.2.symm⟩
  exact (ext l r (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)).2 eq

include G h0 h1 in
theorem strict_open (adj : X.layout.Adj d e) :
    ∃ x y, x ≠ y ∧ X.patch d ∩ X.patch e = edge2 x y ∧
      ∀ u ∈ Ioo (0:ℝ) 1, ∀ f, (1-u) • x + u • y ∈ X.patch f ↔ f = d ∨ f = e := by
  obtain ⟨x,y,n,edge,_⟩ := X.strict_edge G h0 h1 adj
  refine ⟨x,y,n,edge,?_⟩
  intro u hu f
  have m : (1-u) • x + u • y ∈ X.patch d ∩ X.patch e := by
    rw [edge]
    exact ⟨u,⟨hu.1.le,hu.2.le⟩,rfl⟩
  constructor
  · intro h
    by_contra! bad
    have k := X.third_endpoint G h0 h1 adj bad.1.symm bad.2.symm edge m h
    have s := mid_distinct n hu
    exact k.elim s.1.symm s.2.symm
  rintro (rfl|rfl)
  · exact m.1
  exact m.2

#print axioms third_endpoint
#print axioms strict_open
end FreeNet.Distributed.DividerTree.Slabs.Actual
