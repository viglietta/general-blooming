import DividerSpineFull
import DividerSpineCount

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) (p : DividerTree.Support (groups I))

def support : Set Point := region (Z.rowCuts S) (Z.colCuts S) p

theorem support_compact : IsCompact (Z.support S p) := region_compact _ _ _
theorem support_convex : Convex ℝ (Z.support S p) := region_convex _ _ _
theorem support_full : (interior (Z.support S p)).Nonempty :=
  region_full _ _ S.width_eq _

abbrev LineIndex :=
  {a : Test S.leftChain S.rightChain (groups I) // DividerSpine.label a ∈ Z.names S p}

def constraint (j : Z.LineIndex S p) := test (Z.rowCuts S) (Z.colCuts S) p j.val

theorem line_count : Fintype.card (Z.LineIndex S p) ≤ 12 := by
  let f : Z.LineIndex S p → ↥(Z.names S p) :=
    fun j => ⟨DividerSpine.label j.val,j.property⟩
  have inj : Function.Injective f := fun i j h =>
    Subtype.ext (label_inj (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective f inj).trans (by rw [Fintype.card_coe]; exact Z.count S p)

theorem contact (x : Point) (h : x ∈ Z.support S p) (e : x ∉ interior (Z.support S p)) :
    ∃ i, (Z.constraint S p i).val x = 0 := by
  obtain ⟨a,ha⟩ := frontier_test (Z.rowCuts S) (Z.colCuts S) (p:=p) h e
  have z := test_active (Z.rowCuts S) (Z.colCuts S) (u:=x.1) (v:=x.2) (p:=p) ha
  exact ⟨⟨a,Z.active_named S h z⟩,ha⟩

theorem valid_line (j : Z.LineIndex S p) (x : Point) (h : x ∈ Z.support S p) :
    0 ≤ (Z.constraint S p j).val x :=
  (panel_iff (Z.rowCuts S) (Z.colCuts S) (p:=p) (u:=x.1) (v:=x.2)).mp h j.val

theorem polygon : Nonempty (Outline (Z.support S p)) :=
  DividerSpine.outline (Z.constraint S p) (Z.support_compact S p) (Z.support_convex S p)
    (Z.support_full S p) (Z.contact S p)

theorem corners (P : Outline (Z.support S p)) : P.verts.card ≤ 12 :=
  (outline_bound (Z.constraint S p) P (Z.support_convex S p) (Z.contact S p)
    (fun i => .inl (Z.valid_line S p i))).trans (Z.line_count S p)

theorem support_twelve : ∃ P : Outline (Z.support S p), P.verts.card ≤ 12 := by
  obtain ⟨P⟩ := Z.polygon S p
  exact ⟨P,Z.corners S p P⟩

#print axioms support_twelve
end FreeNet.Distributed.Twelve.Scheme
