import DividerSpineContact
import DockFrame

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount SaddlePolygon
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

namespace Front
variable {r : ℝ} {d : Side} {R : Rail r} {x : Point}

theorem Sound.bridge_clear (H : Sound d R) (hx : x ∈ Panel R) (q : ℝ) :
    -(11/10)*(1/r^40) < (move d R q x).x + (move d R q x).y := by
  have K := Bridge.scale H.toSmall
  have T : 0 < 1/r^40 := by linarith only [K.big,K.tall]
  have large : 1000000 * (1/r^3) ≤ 1/r^40 := by
    have hr := H.pos
    field_simp
    linarith only [H.drop 37 0]
  have ne : center R ≤ -2*(1/r) := by
    unfold center
    linarith only [mul_le_mul_of_nonneg_left R.lo T.le,K.big,K.tall]
  have hp := projected_bounds (H.projection hx q)
    (by linarith only [K.big]) ne (by linarith only [K.err,K.small]) K.err
  have lower : -(101/100)*(1/r^40) ≤ d.Y (move d R q x) := by
    have e := hp.1
    unfold center at e
    linarith only [e,mul_le_mul_of_nonneg_left R.hi T.le,K.tall,K.big]
  have sm : R.A ≤ 1/100 := by linarith only [H.plate.A₁,K.tiny]
  have ga : -(2:ℝ) ≤ gap d R q := by
    linarith only [K.tiny,(abs_le.mp (H.error q)).1,(abs_le.mp (motion_bounds H.norm.1 q).1).1]
  have e := (H.kinematics x q).1
  unfold line at e
  have eq : d.X (move d R q x) + d.Y (move d R q x) =
      (move d R q x).x + (move d R q x).y := by cases d <;> first | rfl | exact add_comm _ _
  linarith only [eq,e,large,lower,H.posI, T,hp.2.2.1,
    mul_le_mul_of_nonneg_left lower H.direction,
    mul_le_mul_of_nonneg_right sm T.le,
    mul_le_mul_of_nonneg_left ga hp.2.1]

end Front

namespace Scheme
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) {p : DividerTree.Support (groups I)}
    {z x : Point}

theorem bridge_blade (q : Blade I → ℝ) {b : Blade I} (hx : x ∈ Front.blade Z S b) :
    -(11/10)*S.leftChain.T < (Front.put Z S q b x).x + (Front.put Z S q b x).y := by
  rcases b with l|k
  · exact (Front.soundL Z S l).bridge_clear (Front.panelL Z S l hx) (q (.inl l))
  · exact (Front.soundR Z S k).bridge_clear (Front.panelR Z S k hx) (q (.inr k))

theorem off_hub (hp : p ≠ none) (hz : z ∈ Z.support S p) : z.1+z.2 < 11/10 := by
  rcases p with _|⟨_|_,i⟩
  · contradiction
  · have a := (Z.rowCuts S).home (i:=i) hz.1.1 hz.2.1
    linarith only [a.2,(S.leftChain.side_max hz.1.1).trans_lt S.leftChain.last_bounds.2]
  · have a := (Z.colCuts S).home (i:=i) hz.1.2.1 hz.2.2
    linarith only [a.2,(S.rightChain.side_max hz.1.2.1).trans_lt S.rightChain.last_bounds.2]

theorem bridge_support (hp : p ≠ none) (hz : z ∈ Z.support S p) :
    -(11/10)*S.leftChain.T < (S.leftChain.onto r z).x + (S.leftChain.onto r z).y := by
  simp only [DividerSpine.Chain.onto]
  linarith only [mul_lt_mul_of_pos_left (Z.off_hub S hp hz) S.leftChain.T_pos]

end Scheme
namespace Scale
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (S : Scale I r D)

def dock := dockFrame S.leftChain.T (1/r^3) (r^10)

theorem dock_front (z : Point) :
    (S.dock.basis (coords (S.leftChain.onto r z))).1 =
      S.leftChain.T * (z.1+z.2-17/10) / Real.sqrt 2 := by
  rw [dock,dock_dist]
  simp only [coords,DividerSpine.Chain.onto]
  ring

theorem dock_gap (p : V) (h : -(11/10)*S.leftChain.T < p.x + p.y) :
    (S.dock.basis (coords p)).1 ≤ -1 := by
  rw [dock,dock_dist,div_le_iff₀ (by positivity)]
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [coords]
  linarith only [h2,h,S.leftChain.T_gt]

end Scale
#print axioms Scheme.bridge_support
#print axioms Scheme.bridge_blade
#print axioms Scale.dock_gap
end FreeNet.Distributed.Twelve
