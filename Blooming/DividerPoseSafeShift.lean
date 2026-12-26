import DividerReach
import DividerSpineDisk
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

namespace Scheme

def follow (a : Angles I) : DividerTree.Support (groups I) → V → V
  | none => id
  | some (false,i) => path (a.L Z S) (2*i.val+1)
  | some (true,i) => path (a.R Z S) (2*i.val+2)

def host : Tile I → DividerTree.Support (groups I) := Sum.elim id Z.D.mount

def shifted (a : Angles I) (q : Blade I → ℝ) (i : Tile I) (x : SaddlePolygon.Point) :=
  coords (Z.follow S a (Z.host i) (point (Z.spatial S q i x)))

theorem at_rest (q : Blade I → ℝ) (i : Tile I) (x : SaddlePolygon.Point) :
    Z.shifted S (rest I) q i x = Z.spatial S q i x := by
  unfold shifted
  rcases Z.host i with _ | ⟨_|_,j⟩
  · rfl
  · rw [follow,Front.path_zero (L:=(rest I).L Z S)
      (by intro m; unfold Angles.L; split <;> rfl)
      (by intro m; unfold Angles.L; split <;> rfl)]
    rfl
  · rw [follow,Front.path_zero (L:=(rest I).R Z S)
      (by intro m; unfold Angles.R; split <;> rfl)
      (by intro m; unfold Angles.R; split <;> rfl)]
    rfl

theorem shifted_blade (a : Angles I) (q : Blade I → ℝ) (b : Blade I) (x : SaddlePolygon.Point) :
    Z.shifted S a q (.inr b) x = Front.orbit Z S a (Front.spin Z S q) b x := by
  rcases b with l|k
  · simp only [shifted,host,spatial,Front.put,Front.orbit,Sum.elim_inl,Sum.elim_inr]
    unfold Front.move Front.rotate Front.hinge
    rw [(Front.soundL Z S l).base]
    simp only [Layout.rotL,Front.spin,Spin.dial,one_mul]
    rcases Z.D.left_chain l with e|⟨i,e⟩ <;> rw [e] <;> rfl
  · simp only [shifted,host,spatial,Front.put,Front.orbit,Sum.elim_inr]
    unfold Front.move Front.rotate Front.hinge
    rw [(Front.soundR Z S k).base]
    simp only [Layout.rotR,Front.spin,Spin.dial,one_mul]
    rcases Z.D.right_chain k with e|⟨i,e⟩ <;> rw [e] <;> rfl

theorem zone_compact (i : Tile I) : IsCompact (Z.zone S i) := by
  rcases i with p|l|k
  · exact Z.support_compact S p
  · exact ((Z.board S).bladeL l).G.finite_toSet.isCompact_convexHull ℝ
  · exact ((Z.board S).bladeR k).G.finite_toSet.isCompact_convexHull ℝ

end Scheme

namespace Front

theorem start_stage : Stage Z S (dial r (home I)) := by
  refine .inl ⟨home I,?_,rfl⟩
  have ha : (padded I).legal (init I) :=
    (GuardPadding.legal_iff (ForkTransfer.G I) _ _ (init I)).mpr (ForkTransfer.ha I)
  exact core_clear (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    ((padded I).ready_core ((padded I).initial ha))

theorem stop_stage : Stage Z S (finish Z S) := by
  obtain ⟨p,h⟩ := release_path Z S
  exact .inr (by simpa using h 1)

theorem compact_route :
    ∃ K : Set (Blade I → ℝ), IsCompact K ∧ (∀ q ∈ K, Stage Z S q) ∧
      dial r (home I) ∈ K ∧ finish Z S ∈ K ∧
      (I.canReverse → JoinedIn K (dial r (home I)) (finish Z S)) := by
  by_cases yes : I.canReverse
  · obtain ⟨p,h⟩ := Front.path Z S yes
    refine ⟨Set.range p,isCompact_range p.continuous,?_,⟨0,p.source⟩,⟨1,p.target⟩,
      fun _ => ⟨p,fun t => ⟨t,rfl⟩⟩⟩
    rintro _ ⟨t,rfl⟩
    exact h t
  refine ⟨{dial r (home I),finish Z S},isCompact_singleton.insert _,?_,by simp,by simp,
    fun e => (yes e).elim⟩
  rintro _ (rfl|e)
  · exact start_stage Z S
  rw [Set.mem_singleton_iff] at e
  rw [e]
  exact stop_stage Z S

#print axioms compact_route
end Front
end FreeNet.Distributed.Twelve
