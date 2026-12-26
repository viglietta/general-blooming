import DividerMotionGeometry
import ActualFacesSupports

noncomputable section
namespace SaddleShell.DividerMotion
open ActualFaces
variable {μ t : ℝ} {A : Plate μ t} {X P : Point}

namespace Plate.Face
abbrev cellModel (A : Plate μ t) (s : Panel.Sized A.K μ t) := A.model s A.F.corners

def slot : A.Face → Option (Option A.Edge)
  | .front => none
  | .back => some none
  | .strip i _ => some (some i)

theorem slot_inj : Function.Injective (@slot μ t A) := by
  intro a b e
  cases a <;> cases b <;> simp_all [slot]

variable (s : Panel.Sized A.K μ t)

theorem local_slot (a : A.Face) :
    P ∈ a.region ↔ gap (cellModel A s) a.slot P = 0 ∧ P ∈ cell A.K := by
  cases a with
  | front => exact and_comm
  | back =>
    change (_ ∧ P.2.2 = 1) ↔ 1-P.2.2 = 0 ∧ _
    rw [sub_eq_zero,eq_comm (a := (1:ℝ)),and_comm]
  | strip _ _ => exact and_comm

theorem polygon_system (a : A.Face) (X : Point) :
    X ∈ a.polygon ↔ test (cellModel A s) a.slot X = 0 ∧ ∀ j, 0 ≤ test (cellModel A s) j X := by
  let M := cellModel A s
  change X ∈ M.physical '' a.region ↔ _
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨he,hm⟩ := (local_slot s a).mp hp
    exact ⟨(test_at M _ _).trans he,fun i => ((cell_iff M _).mp hm i).trans_eq (test_at M i p).symm⟩
  rintro ⟨he,hm⟩
  exact ⟨_,(local_slot s a).mpr ⟨he,(cell_iff M _).mpr hm⟩,physical_pull M X⟩

theorem witness_region (a : A.Face) :
    ∃ p ∈ a.region, Strict (gap (cellModel A s)) a.slot p := by
  let F := A.F.fan A.F.corners 0
  have h0 : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have hh : (1/2:ℝ) ∈ UnitRange := ⟨by norm_num,by norm_num⟩
  cases a with
  | front =>
    refine ⟨(F.X 0,F.Y 0,0),⟨⟨h0,fun j => (F.inside j 0 h0).le⟩,rfl⟩,?_⟩
    rintro (_|(_|j)) h
    · exact (h rfl).elim
    · norm_num [gap]
    · exact F.inside j 0 h0
  | back =>
    refine ⟨(F.X 1,F.Y 1,1),⟨⟨h1,fun j => (F.inside j 1 h1).le⟩,rfl⟩,?_⟩
    rintro (_|(_|j)) h
    · exact zero_lt_one
    · exact (h rfl).elim
    · exact F.inside j 1 h1
  | strip i _ =>
    refine ⟨A.F.corners.edge i (1/2) (1/2),A.F.corners.edge_on A.F i hh hh,?_⟩
    rintro (_|(_|j)) h
    · change (0:ℝ) < 1/2
      norm_num
    · change (0:ℝ) < 1-1/2
      norm_num
    · exact A.F.corners.midpoint_strict A.F (show i ≠ j by rintro rfl; exact h rfl) hh

theorem test_relative (a : A.Face) (h : X ∈ a.polygon) :
    X ∈ relativeInterior a.polygon ↔ Strict (test (cellModel A s)) a.slot X := by
  refine relative_iff (test_line _) (test_cont _) (polygon_system s a) ?_ h
  obtain ⟨p,hp,hs⟩ := witness_region s a
  refine ⟨(cellModel A s).physical p,⟨p,hp,rfl⟩,?_⟩
  intro j hj
  rw [test_at]
  exact hs j hj

include s in
theorem only_face {a b : A.Face} (hx : X ∈ relativeInterior a.polygon) (hy : X ∈ b.polygon) :
    a = b := by
  apply slot_inj
  by_contra ne
  exact ((test_relative s a (member hx)).mp hx b.slot (Ne.symm ne)).ne'
    ((polygon_system s b _).mp hy).1

include s in
theorem no_join {a : A.Face} {i : A.Edge} (he : (A.K i).shift < 0)
    (hx : A.physical P ∈ relativeInterior a.polygon) (hy : OnSide A.K i P.1 P.2.1 P.2.2) :
    False := by
  have ne : some (some i) ≠ a.slot := by
    cases a with
    | front | back => simp [slot]
    | strip j hj =>
      intro eq
      have e : i = j := Option.some.inj (Option.some.inj eq)
      exact he.not_ge (e.symm ▸ hj.le)
  have ht := (test_relative s a (member hx)).mp hx _ ne
  change 0 < test (cellModel A s) (some (some i)) ((cellModel A s).physical P) at ht
  rw [test_at] at ht
  exact ht.ne' hy.2

#print axioms only_face
#print axioms no_join
end Plate.Face
end SaddleShell.DividerMotion
