import DividerSpineOriginal

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddlePolygon SaddlePolygon.Ortho
open SaddleShell (mix3 UnitRange bridgeCoordinates)
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}

namespace Scale
variable (S : Scale I r D)

def cover : Slice where
  frame := S.dock
  space z := coords (S.leftChain.onto r z)
  embedded := fun _ _ e => S.leftChain.onto_injective r (congrArg Frame.xyz e)
  planar z := by
    have h : Q (1/r^3) (r^10) S.dock.origin = 0 := by
      simp [dock,dockFrame,acrossOrigin,Q]
    rw [frame_height _ rfl h]
    change Q _ _ (S.leftChain.onto r z) / _ = _
    rw [S.leftChain.onto_plane,zero_div]
  affine p q u := by
    rw [← basis_mix]
    apply congrArg S.dock.basis
    ext <;> simp only [coords,DividerSpine.Chain.onto,mix3,Ortho.mix] <;> ring

theorem cover_x (z : Point) :
    (S.cover.chart.f z).1 = S.leftChain.T * (z.1+z.2-17/10) / Real.sqrt 2 :=
  S.dock_front z

end Scale

namespace Scheme
variable (Z : Scheme I) (S : Scale I r D) (p : DividerTree.Support (groups I))

def baseSheet : DividerSpine.Sheet where
  region := Z.support S p
  outline := Classical.choice (Z.polygon S p)
  chart := S.cover.chart
  frame := S.cover.place

abbrev base := (Z.baseSheet S p).original

theorem base_map (z : Point) :
    (Z.baseSheet S p).world z = coords (S.leftChain.onto r z) :=
  S.cover.place_front z

theorem base_front (X : SaddleShell.Point) :
    X ∈ (Z.base S p).front ↔ ∃ z ∈ Z.support S p, coords (S.leftChain.onto r z) = X := by
  rw [DividerSpine.Sheet.front]
  simp only [Z.base_map]
  rfl

theorem base_count : (Z.base S p).polygon.verts.card ≤ 12 :=
  (Z.baseSheet S p).count.trans_le (Z.corners S p _)

theorem spare_corners : DividerSpine.Consecutive (Z.baseSheet S none).outline
    (9/10,8/10) (8/10,9/10) :=
  DividerSpine.bridge_edge _ _ S.width_eq _

def spare : (Z.base S none).Edge :=
  (Z.baseSheet S none).number (Z.spare_corners S).choose

theorem spare_slack (z : Point) :
    ((Z.base S none).side (Z.spare S)).slack z.1 z.2 0 = -z.1 := by
  let A := Z.baseSheet S none
  let i := (Z.spare_corners S).choose
  have hi := (Z.spare_corners S).choose_spec
  have e : A.original.polygon.labels A.original.start (Z.spare S) = A.chart.start A.outline i :=
    (A.original.polygon.labels A.original.start).apply_symm_apply _
  change (A.original.polygon.side 0 (A.original.polygon.labels A.original.start (Z.spare S))).slack _ _ _ = _
  rw [e]
  apply Iso.reflected.normal A.outline i S.cover.chart
  · change -(S.cover.chart.f i.val).1 = 0
    rw [S.cover_x,show i.val = _ from hi.1]; norm_num
  · change -(S.cover.chart.f (A.outline.next i).val).1 = 0
    rw [S.cover_x,show (A.outline.next i).val = _ from hi.2]; norm_num
  · intro y hy
    change 0 ≤ -(S.cover.chart.f y).1
    rw [S.cover_x]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos S.leftChain.T_pos.le (sub_nonpos.mpr hy.1.2.2.2))
      (Real.sqrt_nonneg _))

theorem docking (P : SaddleShell.Point) :
    S.dock.basis ((Z.base S none).frame.f P) =
      bridgeCoordinates ((Z.base S none).side (Z.spare S)) P := by
  let k := (Z.base S none).side (Z.spare S)
  have h : k.a = 1 ∧ k.b = 0 ∧ k.h = 0 := by
    have o := Z.spare_slack S (0,0)
    have a := Z.spare_slack S (1,0)
    have b := Z.spare_slack S (0,1)
    unfold k
    simp only [SaddleShell.Side.slack] at o a b
    exact ⟨by linarith,by linarith,by linarith⟩
  change S.dock.basis (S.dock.basis.symm (P.1,P.2.2,P.2.1)) =
    bridgeCoordinates k P
  rw [Homeomorph.apply_symm_apply]
  simp [bridgeCoordinates,SaddleShell.excess,h.1,h.2.1,h.2.2]

theorem spare_zero {X : SaddleShell.Point} (h : X ∈ (Z.base S none).foot (Z.spare S)) :
    (S.dock.basis X).1 = 0 := by
  obtain ⟨z,_,e,rfl⟩ := h
  rw [Z.docking]
  unfold bridgeCoordinates SaddleShell.excess
  unfold SaddleShell.Side.slack at e
  dsimp only
  linarith only [e]

#print axioms docking
#print axioms spare_zero
#print axioms base_front
end Scheme
end FreeNet.Distributed.Twelve
