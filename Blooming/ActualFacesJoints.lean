import ActualFacesIncidence

noncomputable section
namespace SaddleShell.ActualFaces
open Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {m n : Option ι} {P Q R : Point} {C : Cuts F} {t : ℝ}

def inside (F : Family H μ) (m : Option ι) : Set Point :=
  (F.panel m).physical '' cell (F.panel m).K

theorem in_cell {l : Cuts.Label F m} (h : R ∈ C.polygon ⟨m,l⟩) : R ∈ inside F m := by
  obtain ⟨p,_,rfl⟩ := h
  exact ⟨p.pos,p.exterior.1,rfl⟩

theorem joined_left {i : ι} (hp : OnSide (F.panel none).K (F.root i) P.1 P.2.1 P.2.2) :
    (F.panel none).physical P ∈ inside F (some i) := by
  obtain ⟨u,hu,he⟩ := (F.panel none).on_edge (F.root i) (P := P) hp
  have e := (F.panel (some i)).A.edge_on (F.panel (some i)).F (F.blade i) hu hp.1.1
  exact ⟨(F.panel (some i)).A.edge (F.blade i) u P.2.2,e.1,
    (F.joined i _ _).trans (congrArg (F.panel none).physical he.symm)⟩

theorem joined_right {i : ι}
    (hp : OnSide (F.panel (some i)).K (F.blade i) P.1 P.2.1 P.2.2) :
    (F.panel (some i)).physical P ∈ inside F none := by
  obtain ⟨u,hu,he⟩ := (F.panel (some i)).on_edge (F.blade i) (P := P) hp
  have e := (F.panel none).A.edge_on (F.panel none).F (F.root i) hu hp.1.1
  exact ⟨(F.panel none).A.edge (F.root i) u P.2.2,e.1,
    (F.joined i _ _).symm.trans (congrArg (F.panel (some i)).physical he.symm)⟩

theorem cell_chord (hp : P ∈ inside F m) (hq : Q ∈ inside F m)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : mix3 P Q t ∈ inside F n) :
    P ∈ inside F n ∧ Q ∈ inside F n := by
  by_cases h : m = n
  · subst n; exact ⟨hp,hq⟩
  obtain ⟨X,hx,rfl⟩ := hp
  obtain ⟨Y,hy,rfl⟩ := hq
  obtain ⟨Z,hz,he⟩ := he
  rw [← (F.panel m).affine] at he
  have hr := mix_in (cell_convex _) hx hy (show t ∈ UnitRange from ⟨ht.1.le,ht.2.le⟩)
  cases m with
  | none =>
    cases n with
    | none => contradiction
    | some i =>
      have ha := (F.contact_data hr hz he.symm).1.2
      have hb := contact_mix hx hy ht rfl (F.root i) ha
      exact ⟨joined_left ⟨hx,hb.1⟩,joined_left ⟨hy,hb.2⟩⟩
  | some i =>
    cases n with
    | none =>
      have ha := (F.contact_data hz hr he).2.1.2
      have hb := contact_mix hx hy ht rfl (F.blade i) ha
      exact ⟨joined_right ⟨hx,hb.1⟩,joined_right ⟨hy,hb.2⟩⟩
    | some j => exact (F.disjoint_cells (fun e => h (congrArg some e)) hr hz he.symm).elim

theorem inside_test (hp : P ∈ inside F m) (j : Slot (F.panel m)) :
    0 ≤ test (F.panel m) j P := by
  obtain ⟨X,hx,rfl⟩ := hp
  rw [test_at]
  exact (cell_iff _ _).mp hx j

theorem face_chord {d e : Cuts.Id F} (hp : P ∈ C.polygon d) (hq : Q ∈ C.polygon d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : mix3 P Q t ∈ C.polygon e) :
    P ∈ C.polygon e ∧ Q ∈ C.polygon e := by
  obtain ⟨m,l⟩ := d
  obtain ⟨n,k⟩ := e
  obtain ⟨ha,hb⟩ := cell_chord (in_cell hp) (in_cell hq) ht (in_cell he)
  have hz := ((system C k _).mp he).1
  rw [test_line] at hz
  obtain ⟨hx,hy⟩ := zero_mix (inside_test ha _) (inside_test hb _) ht hz
  exact ⟨(system C k P).mpr ⟨hx,inside_test ha⟩,(system C k Q).mpr ⟨hy,inside_test hb⟩⟩

def ProperFace (S T : Set Point) : Prop :=
  T ⊂ S ∧ Convex ℝ T ∧
    ∀ P ∈ S, ∀ Q ∈ S, ∀ t ∈ Ioo (0:ℝ) 1, mix3 P Q t ∈ T → P ∈ T ∧ Q ∈ T

theorem proper_joint [Fintype ι] (C : Cuts F) {d e : Cuts.Id F} (h : d ≠ e) :
    ProperFace (C.polygon d) (C.Joint d e) := by
  refine ⟨⟨fun _ hx => hx.1,?_⟩,(C.polygon_convex d).inter (C.polygon_convex e),?_⟩
  · intro bad
    obtain ⟨m,l⟩ := d
    obtain ⟨X,hx,hs⟩ := witness C l
    exact h (strict_only hx hs e (bad hx).2).symm
  · intro P hp Q hq t ht hh
    obtain ⟨a,b⟩ := face_chord (e := e) hp hq ht hh.2
    exact ⟨⟨hp,a⟩,⟨hq,b⟩⟩

theorem face_to_face [Fintype ι] (C : Cuts F) {d e : Cuts.Id F} (h : d ≠ e) :
    ProperFace (C.polygon d) (C.Joint d e) ∧ ProperFace (C.polygon e) (C.Joint d e) :=
  ⟨proper_joint C h,by rw [C.joint_comm d e]; exact proper_joint C h.symm⟩

#print axioms face_to_face
end SaddleShell.ActualFaces
