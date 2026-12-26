import SolverBookHingePass
import SolverBookHingeLanding

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open Growth Growth.Cover Output Set
open BridgeMotion
set_option synthInstance.maxHeartbeats 100000

open HingeTurn Real
open TriangleTree.Blade (source source_spec source_cancel)
open Joint (endVal)
namespace Template.Track

open Landing

variable {M : Template I} {f : M.Fits μ} {D : Track I}
  {z : ℝ} {P X : Point}

def floor (z : ℝ) : Layer := if z = 0 then .front else .back

def level (I : SingleCut.Instance k) : Skin I → Layer
  | .inl (.inl (.inl _)) => .front
  | .inl (.inl (.inr _)) => .side
  | .inl (.inr _) => .back
  | .inr ⟨p,_⟩ => floor (endVal (select I p).1)

def stationPoint (D : Track I) (M : Template I) (f : M.Fits μ) (x : Casing.Cut I) :=
  (M.inspect f).f (D.location M f x)

variable (a : Parallel D M f) (b : M.Room μ)

include a in
theorem Parallel.test (x : Bay I) (d : z = 0 ∨ z = 1)
    (y : (M.port f x).Released z P) :
    BridgeMotion.fits (μ^10) (thickness μ) (floor z)
      ((M.inspect f).f ((D.pose M f z x).f P)) := by
  let U := (M.inspect f).f ((D.pose M f z x).f P)
  have e : U.2.1 = z*thickness μ := a.depth x y.level
  unfold floor
  rcases d with d|d
  · rw [ite_eq_left d]
    exact e.trans (by rw [d,zero_mul])
  rw [ite_eq_right (by rw [d]; norm_num)]
  rw [d,one_mul] at e
  refine ⟨e,?_⟩
  have m : pass (M.wrap f).R (Spread.link _) U := a.permission y
  change U.1 ≤ μ^10
  generalize U = V at m e ⊢
  rcases m with v|v|⟨Q,h,rfl⟩
  · exact ((Gauge.thick f.seam.small).1.ne (v.1.symm.trans e)).elim
  · exact v.2
  have g : ((M.wrap f).R.K (Spread.link _)).shift = μ^10 := M.door_shift f
  exact (anchor_shape g h).1.le.trans (mul_le_of_le_one_left (pow_pos f.seam.small.1 _).le h.1.1.2)

open FanSample.Deck (vertices)

theorem bridge_test {j : Fin 2}
    (q : X ∈ convexHull ℝ (vertices ((M.wrap f).link j))) :
    BridgeMotion.fits (μ^10) (thickness μ) .side
      ((M.inspect f).f ((D.pose M f 0 (.right none)).f
        ((M.port f (.right none)).released X))) := by
  let C := (M.wrap f).R
  let i := Spread.link (Fintype.card (B I))
  have m : X ∈ Block.wall C i := by
    rw [Block.strip_image]
    exact mem_iUnion.mpr ⟨j,q⟩
  obtain ⟨u,v,z,t,rfl⟩ := m
  let U := M.port f (.right none)
  change BridgeMotion.fits _ _ .side ((M.inspect f).f (M.R.E.f
    (SaddleShell.placed (thickness μ) (U.pull (U.base (C.A.edge i u z))))))
  rw [U.pull_base,M.inspect_right]
  have e : (C.K i).shift = μ^10 := M.door_shift f
  have h : RimAt C.K i (C.A.edge i u z) := Block.along C i v t
  exact ⟨_,h.1.1,anchor_shape e h⟩

include a b in
theorem Parallel.triangle (i : Skin I)
    (h : X ∈ convexHull ℝ (M.parked f '' (net I).corners i)) :
    BridgeMotion.fits (μ^10) (thickness μ) (level I i)
      ((M.inspect f).f ((D.after M f i).f X)) := by
  have v := M.carries f b i h
  rw [D.read_at M f i v]
  rw [M.placed_corners f b] at h
  rcases i with ((i|j)|i)|⟨p,j⟩
  · have e : floor 0 = .front := ite_eq_left rfl
    rw [level,← e]
    exact a.test (Bay.cover (piece I i)) (z:=0) (P:=(M.port f (Bay.cover (piece I i))).released X)
      (.inl rfl) ⟨⟨le_rfl,zero_le_one⟩,Station.board_depth (M.wrap f) (piece I i)
        ⟨le_rfl,zero_le_one⟩ h,_,v,rfl⟩
  · exact bridge_test (M:=M) (f:=f) (D:=D) (j:=j) h
  · have e : floor 1 = .back := ite_eq_right one_ne_zero
    rw [level,← e]
    exact a.test (Bay.cover (piece I i)) (z:=1) (P:=(M.port f (Bay.cover (piece I i))).released X)
      (.inr rfl) ⟨⟨zero_le_one,le_rfl⟩,Station.board_depth (M.wrap f) (piece I i)
        ⟨zero_le_one,le_rfl⟩ h,_,v,rfl⟩
  have l : endVal (select I p).1 ∈ UnitRange := by cases (select I p).1 <;> simp [endVal,UnitRange]
  exact a.test (Bay.outer p) (z:=endVal (select I p).1)
    (P:=(M.port f (Bay.outer p)).released X)
    (by cases (select I p).1 <;> simp [endVal])
    ⟨l,Station.outer_depth (M.wrap f) p X,_,v,rfl⟩

include a b in
theorem Parallel.chart (i : Skin I) (x : Casing.Cut I) (h : x ∈ (net I).corners i) :
    BridgeMotion.fits (μ^10) (thickness μ) (level I i) (D.stationPoint M f x) := by
  rw [stationPoint,← D.carry M f b a.links i h]
  exact a.triangle b i (subset_convexHull ℝ _ ⟨x,h,rfl⟩)

#print axioms Parallel.chart
end Template.Track
end TriangleTree.Book.Jacket
