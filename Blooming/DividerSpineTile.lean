import DividerSpineAxis

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleKin SaddlePolygon
open SaddleShell (mix3 UnitRange)
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) (q : Blade I → ℝ)

def rowSheet (l : Row I) : DividerSpine.Sheet where
  region := Front.blade Z S (.inl l)
  outline := ((Z.board S).bladeL l).poly
  chart := (Front.soundL Z S l).slice.chart
  frame := (Front.soundL Z S l).place (q (.inl l))

def colSheet (k : Col I) : DividerSpine.Sheet where
  region := Front.blade Z S (.inr k)
  outline := ((Z.board S).bladeR k).poly
  chart := (Front.soundR Z S k).slice.chart
  frame := (Front.soundR Z S k).place (q (.inr k))

def sheet : Tile I → DividerSpine.Sheet :=
  Sum.elim (Z.baseSheet S) (Sum.elim (Z.rowSheet S q) (Z.colSheet S q))

abbrev panelAt (i : Tile I) := (Z.sheet S q i).original

theorem region_eq (i : Tile I) : (Z.sheet S q i).region = Z.zone S i := by
  rcases i with p|l|k <;> rfl

theorem world_eq (i : Tile I) (z : Point) :
    (Z.sheet S q i).world z = Z.spatial S q i z := by
  rcases i with p|l|k
  · exact Z.base_map S p z
  · exact (Front.soundL Z S l).place_read _ _
  · exact (Front.soundR Z S k).place_read _ _

theorem front_iff (i : Tile I) (X : SaddleShell.Point) :
    X ∈ (Z.panelAt S q i).front ↔ ∃ z ∈ Z.zone S i, Z.spatial S q i z = X := by
  rw [DividerSpine.Sheet.front]
  simp only [Z.region_eq,Z.world_eq]

theorem twelve_sides (i : Tile I) : (Z.panelAt S q i).polygon.verts.card ≤ 12 := by
  rcases i with p|b
  · exact Z.base_count S p
  rw [DividerSpine.Sheet.count]
  have h : (Z.board S).sides b ≤ 12 := ((Z.board S).sizes b).2.trans (Z.costs b).2
  rcases b with l|k <;> exact h

theorem spare_spatial {X : SaddleShell.Point}
    (h : X ∈ (Z.panelAt S q (root I)).foot (Z.spare S)) :
    (S.dock.basis X).1 = 0 := Z.spare_zero S h

theorem away {i : Tile I} (ne : i ≠ root I)
    {X : SaddleShell.Point} (h : X ∈ (Z.panelAt S q i).front) :
    (S.dock.basis X).1 ≤ -1 := by
  obtain ⟨x,hx,rfl⟩ := (Z.front_iff S q i _).mp h
  exact Z.off_dock S q ne hx

variable {q}
theorem incidence (stage : Front.Stage Z S q) {i j : Tile I} (ne : i ≠ j)
    {X : SaddleShell.Point} (hi : X ∈ (Z.panelAt S q i).front)
    (hj : X ∈ (Z.panelAt S q j).front) : Z.link i j ∨ Z.link j i := by
  obtain ⟨x,hx,rfl⟩ := (Z.front_iff S q i _).mp hi
  obtain ⟨y,hy,e⟩ := (Z.front_iff S q j _).mp hj
  exact Z.connected S stage ne hx hy e.symm

theorem no_triple (stage : Front.Stage Z S q) {i j k : Tile I} (ne : i ≠ j)
    (ne' : i ≠ k) {X : SaddleShell.Point} (hi : X ∈ (Z.panelAt S q i).front)
    (hj : X ∈ (Z.panelAt S q j).front) (hk : X ∈ (Z.panelAt S q k).front) :
    j = k := by
  obtain ⟨x,hx,rfl⟩ := (Z.front_iff S q i _).mp hi
  obtain ⟨y,hy,e⟩ := (Z.front_iff S q j _).mp hj
  obtain ⟨z,hz,f⟩ := (Z.front_iff S q k _).mp hk
  exact Z.triple S stage ne ne' hx hy hz e.symm f.symm

#print axioms front_iff
#print axioms twelve_sides
#print axioms no_triple
end FreeNet.Distributed.Twelve.Scheme
