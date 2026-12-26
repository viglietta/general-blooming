import WeldCellRelative

noncomputable section
namespace Welded
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open ContinuousBlooming.Drawings.Integer.Gate
open SurfaceExact.Polygon
open scoped Classical
open Set Relation Filter Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {f : File} {i j k : Rows f} {p x y : Point}
variable {r : ContactPolicy}

def RigidFaces (f : File) (send : Rows f → Point → ℝ → Point) : Prop :=
  ∀ t ∈ Corner.Time, ∀ i j, sameFace f i j →
    ∀ p ∈ polygon (solid f) i, ∀ q ∈ polygon (solid f) j,
      sqDist (send i p t) (send j q t) = sqDist p q

def DisjointInteriors (f : File) (send : Rows f → Point → ℝ → Point) : Prop :=
  ∀ t ∈ Corner.Time, ∀ i j, ¬sameFace f i j →
    ∀ p ∈ polygon (solid f) i, ∀ q ∈ polygon (solid f) j,
      RelativeInterior (wholeFace f i) p → RelativeInterior (wholeFace f j) q →
        send i p t ≠ send j q t

theorem geometric_faces (h : Valid f) (M : Motion (solid f) r) :
    FaceConditions (f:=f) M ↔ RigidFaces f M.send ∧ DisjointInteriors f M.send := by
  constructor
  · intro a
    refine ⟨fun t ht => (a t ht).1,?_⟩
    intro t ht i j n p hp q hq u v eq
    have m := (h.interiorPoint_iff_relative hp).mpr u
    have k := (a t ht).2 i j p hp q hq m ((h.interiorPoint_iff_relative hq).mpr v) eq
    exact n (m j (k.symm ▸ hq))
  rintro ⟨u,v⟩ t ht
  refine ⟨u t ht,?_⟩
  intro i j p hp q hq a b eq
  by_cases s : sameFace f i j
  · apply FiniteDrawing.equal
    rw [← u t ht i j s p hp q hq,eq]
    simp [sqDist]
  exact (v t ht i j s p hp q hq ((h.interiorPoint_iff_relative hp).mp a)
    ((h.interiorPoint_iff_relative hq).mp b) eq).elim

theorem geometric_decision (r : ContactPolicy) (b : Bool) (f : File) :
    problem r b (code f) ↔ Valid f ∧
      ∃ M : Motion (solid f) r, RigidFaces f M.send ∧ DisjointInteriors f M.send ∧
        (b = true → M.Strict) := by
  rw [face_decision]
  apply and_congr_right
  intro h
  exact exists_congr fun M => by rw [geometric_faces h M,and_assoc]

structure Attempt (f : File) where
  send : Rows f → Point → ℝ → Point
  continuous : ∀ i, ∀ p ∈ polygon (solid f) i, Continuous (send i p)
  start : ∀ i, ∀ p ∈ polygon (solid f) i, send i p 0 = p
  finish : ∀ i, ∀ v ∈ solid f i, send i v.1 4 = v.2
  retains : ∀ i j, ∀ p ∈ polygon (solid f) i, p ∈ polygon (solid f) j →
    send i p 4 = send j p 4 → ∀ t ∈ Corner.Time, send i p t = send j p t
  rigid : RigidFaces f send

theorem geometric_open_faces (f : File) :
    problem .openFaces false (code f) ↔ Valid f ∧ ∃ M : Attempt f, DisjointInteriors f M.send := by
  rw [geometric_decision]
  constructor
  · rintro ⟨h,M,u,v,_⟩
    exact ⟨h,⟨M.send,M.continuous,M.start,M.finish,M.retains,u⟩,v⟩
  rintro ⟨h,M,v⟩
  refine ⟨h,⟨M.send,M.continuous,M.start,M.finish,?_,M.retains,?_⟩,
    M.rigid,v,fun e => (Bool.false_ne_true e).elim⟩
  · intro i p hp q hq t ht
    exact M.rigid t ht i i ReflTransGen.refl p hp q hq
  intro i j p hp q hq t ht eq pi qj
  by_cases n : sameFace f i j
  · have k := M.rigid t ht i j n p hp q hq
    rw [eq] at k
    have e : p = q := FiniteDrawing.equal (by simpa [sqDist] using k.symm)
    exact (pi j (e.symm ▸ hq)).symm
  have a := (h.interior_iff hp).mpr (.inl pi)
  have b := (h.interior_iff hq).mpr (.inl qj)
  exact (v t ht i j n p hp q hq ((h.interiorPoint_iff_relative hp).mp a)
    ((h.interiorPoint_iff_relative hq).mp b) eq).elim

theorem forced_interior_collision (h : Valid f) (no : ¬problem .openFaces false (code f))
    (M : Attempt f) :
    ∃ t ∈ Corner.Time, ∃ i j, ¬sameFace f i j ∧
      ∃ p ∈ polygon (solid f) i, ∃ q ∈ polygon (solid f) j,
        RelativeInterior (wholeFace f i) p ∧ RelativeInterior (wholeFace f j) q ∧
          M.send i p t = M.send j q t := by
  have bad : ¬DisjointInteriors f M.send := fun k => no ((geometric_open_faces f).mpr ⟨h,M,k⟩)
  unfold DisjointInteriors at bad
  push Not at bad
  exact bad

end Welded
