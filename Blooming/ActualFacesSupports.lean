import ActualFacesSpace

noncomputable section
namespace SaddleShell.ActualFaces
open Set Crease

variable {D : Set Point} {μ : ℝ} (M : Model D μ)
abbrev Slot := Option (Option (Fin (M.n+1)))

def component (V R : Point) :=
  dot3 (sub3 (M.E.f V) (M.E.f 0)) (sub3 R (M.E.f 0))

def pull (R : Point) : Point :=
  (component M (1,0,0) R,component M (0,1,0) R,component M (0,0,1) R / M.t)

theorem pull_physical (P : Point) : pull M (M.physical P) = P := by
  simp only [pull,component,Model.physical,M.E.polarized]
  simp [placed,dot3,sub3,
    mul_div_cancel_right₀ _ M.positive.ne']

theorem physical_pull (R : Point) : M.physical (pull M R) = R := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := M.E.onto R
  have e : M.E.f (x,y,z) = M.physical (x,y,z/M.t) := by
    simp [Model.physical,placed,div_mul_cancel₀ _ M.positive.ne']
  rw [e,pull_physical]

def gap : Slot M → Point → ℝ
  | none,P => P.2.2
  | some none,P => 1 - P.2.2
  | some (some j),P => (M.K j).slack P.1 P.2.1 P.2.2

def test (j : Slot M) (R : Point) := gap M j (pull M R)

theorem test_at (j : Slot M) (P : Point) : test M j (M.physical P) = gap M j P := by
  rw [test,pull_physical]

theorem test_cont (j : Slot M) : Continuous (test M j) := by
  have h : Continuous (pull M) := by unfold pull component dot3 sub3; fun_prop
  apply Continuous.comp (g := gap M j) _ h
  rcases j with _|(_|j) <;> change Continuous (fun P => gap M _ P) <;> simp only [gap,Side.slack] <;> fun_prop

theorem test_line (j : Slot M) : Line (test M j) := by
  intro P Q t
  rw [← physical_pull M P,← physical_pull M Q,← M.affine,test_at,test_at,test_at]
  rcases j with _|(_|j) <;> simp only [gap,Side.slack,mix3] <;> ring

theorem cell_iff (P : Point) : P ∈ cell M.K ↔ ∀ j, 0 ≤ gap M j P := by
  constructor
  · intro h
    rintro (_|(_|j))
    · exact h.1.1
    · exact sub_nonneg.mpr h.1.2
    · exact h.2 j
  · intro h
    exact ⟨⟨h none,sub_nonneg.mp (h (some none))⟩,fun j => h (some (some j))⟩

variable {ι : Type*} {H : Ports ι} {F : Family H μ} {m : Option ι}

def code : Cuts.Label F m → Slot (F.panel m)
  | .front => none
  | .rear => some none
  | .side j _ => some (some j)

theorem code_inj : Function.Injective (code (F := F) (m := m)) := by
  intro d e h
  cases d <;> cases e <;> simp_all [code]

theorem local_iff (l : Cuts.Label F m) (P : Point) :
    P ∈ Cuts.region l ↔ gap (F.panel m) (code l) P = 0 ∧ P ∈ cell (F.panel m).K := by
  cases l with
  | front => exact and_comm
  | rear =>
    change (_ ∧ P.2.2 = 1) ↔ 1 - P.2.2 = 0 ∧ _
    rw [sub_eq_zero,eq_comm (a := (1:ℝ)),and_comm]
  | side j hj => exact and_comm

variable (C : Cuts F)

theorem system (l : Cuts.Label F m) (R : Point) :
    R ∈ C.polygon ⟨m,l⟩ ↔ test (F.panel m) (code l) R = 0 ∧ ∀ j, 0 ≤ test (F.panel m) j R := by
  constructor
  · intro h
    obtain ⟨P,hp,rfl⟩ := (C.lies_iff l).mp h
    simpa only [test_at,← cell_iff] using (local_iff l P).mp hp
  · intro h
    exact (C.lies_iff l).mpr ⟨_,(local_iff l _).mpr ⟨h.1,(cell_iff _ _).mpr h.2⟩,physical_pull _ _⟩

theorem local_witness (l : Cuts.Label F m) :
    ∃ P ∈ Cuts.region l, Strict (gap (F.panel m)) (code l) P := by
  let N := F.panel m
  let A := N.F.fan N.A 0
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have hh : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
  cases l with
  | front =>
    refine ⟨(A.X 0,A.Y 0,0),⟨⟨h0,fun j => (A.inside j 0 h0).le⟩,rfl⟩,?_⟩
    rintro (_|(_|j)) h
    · exact (h rfl).elim
    · norm_num [gap]
    · exact A.inside j 0 h0
  | rear =>
    refine ⟨(A.X 1,A.Y 1,1),⟨⟨h1,fun j => (A.inside j 1 h1).le⟩,rfl⟩,?_⟩
    rintro (_|(_|j)) h
    · exact zero_lt_one
    · exact (h rfl).elim
    · exact A.inside j 1 h1
  | side j hj =>
    refine ⟨N.A.edge j (1/2) (1/2),N.A.edge_on N.F j hh hh,?_⟩
    rintro (_|(_|k)) h
    · change (0:ℝ) < 1/2
      norm_num
    · change (0:ℝ) < 1-1/2
      norm_num
    · exact N.A.midpoint_strict N.F (show j ≠ k by rintro rfl; exact h rfl) hh

theorem witness (l : Cuts.Label F m) :
    ∃ R ∈ C.polygon ⟨m,l⟩, Strict (test (F.panel m)) (code l) R := by
  obtain ⟨P,hp,hs⟩ := local_witness l
  refine ⟨_,(C.lies_iff l).mpr ⟨P,hp,rfl⟩,?_⟩
  intro j hj
  rw [test_at]
  exact hs j hj

theorem relative_test (l : Cuts.Label F m) {R : Point} (hp : R ∈ C.polygon ⟨m,l⟩) :
    R ∈ relativeInterior (C.polygon ⟨m,l⟩) ↔ Strict (test (F.panel m)) (code l) R :=
  relative_iff (test_line _) (test_cont _) (system C l) (witness C l) hp

#print axioms relative_test
end SaddleShell.ActualFaces
