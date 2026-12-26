import StripPositiveShell
noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}
open DividerTree.Slabs

namespace Setup
variable (B : Setup Z S ε M) (A C : Script Z S)

theorem endpoint (i : Tile I) (t : ℝ) (rear : Bool) (P : Point) :
    (B.get A i).rotate t rear 1 P = (B.get C i).rotate t rear 1 P := by
  rw [Joint.rotate,Joint.rotate,B.frame A,B.frame C,(B.get A i).finish,(B.get C i).finish,
    Joint.dx,Joint.dx,B.initial A,B.initial C]

theorem landing (i : Tile I) (t : ℝ) (rear : Bool) (P : Point) :
    SaddleShell.DividerMotion.run t rear 1 (B.walk A i) P =
    SaddleShell.DividerMotion.run t rear 1 (B.walk C i) P := by
  by_cases e : i = Scheme.root I
  · subst i
    rw [B.root,B.root]
  obtain ⟨j,w⟩ := Z.predecessor i e
  rw [B.step A w,B.step C w,SaddleShell.DividerMotion.run,SaddleShell.DividerMotion.run,
    B.endpoint A C,landing j]
termination_by Z.grade i
decreasing_by exact (Z.rank w).le

end Setup

namespace Shell
variable {B : Setup Z S ε M} (H : Shell B μ t η) (b : Budget Z S ε M η)
  (A C : Script Z S)

theorem bridge_index : (H.actual A b).snapshot.bridge.2.val.val = H.spare.val := rfl
theorem plate_eq : (H.actual A b).snapshot.plate = H.plate := rfl
theorem frame_eq : (H.actual A b).snapshot.frame = (B.F (Scheme.root I)).basis := rfl
theorem end_eq (i : Tile I) (rear : Bool) (P : Point) :
    (H.actual A b).snapshot.last i rear P =
    SaddleShell.DividerMotion.run t rear 1 (B.walk A i) P := rfl

theorem independent :
    (H.actual A b).snapshot = (H.actual C b).snapshot := by
  refine Snapshot.eq _ _
    ((H.plate_eq b A).trans (H.plate_eq b C).symm)
    ((H.bridge_index b A).trans (H.bridge_index b C).symm)
    ((H.frame_eq b A).trans (H.frame_eq b C).symm) ?_
  funext i rear P
  exact (H.end_eq b A i rear P).trans ((B.landing A C i t rear P).trans
    (H.end_eq b C i rear P).symm)

def fixedInput := (H.actual (direct Z S) b).snapshot

theorem strict_net : (H.actual A b).StrictDrawing :=
  (H.actual A b).strict (H.first_safe A b) (H.last_safe A b)

theorem strict (yes : I.canReverse) :
    (H.fixedInput b).data.Blooms .strict := by
  obtain ⟨a,y⟩ := H.flight b yes
  rw [fixedInput,H.independent b _ a,← (H.actual a b).blooms_static]
  exact ⟨(H.actual a b).pathOf y,(H.actual a b).path_clean (H.first_safe a b)
    (H.last_safe a b) y⟩

theorem every_rule (yes : I.canReverse) (phys : (H.tree (direct Z S)).Physical) :
    ∀ rule, (H.fixedInput b).data.Blooms rule := by
  have w := H.strict b yes
  rw [fixedInput,← (H.actual (direct Z S) b).blooms_static] at w
  obtain ⟨M,k⟩ := w
  intro rule
  rw [fixedInput,← (H.actual (direct Z S) b).blooms_static]
  exact ⟨M,(H.actual (direct Z S) b).strongest phys (H.first_safe _ b) (H.last_safe _ b) M k rule⟩

theorem reach (yes : I.canReverse) :
    ∃ a : Script Z S, (H.actual a b).ExactBloom ∧ (H.actual a b).snapshot = H.fixedInput b ∧
    (H.fixedInput b).data.Blooms .strict := by
  obtain ⟨a,y⟩ := H.flight b yes
  exact ⟨a,y,H.independent b _ _,H.strict b yes⟩

#print axioms independent
#print axioms reach
#print axioms every_rule
end Shell
end SaddleMount.Strip.Positive
end
