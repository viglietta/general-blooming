import DividerMotionContact
import PolygonBoundaryLabels

noncomputable section
namespace SaddleShell.DividerMotion
open Set SaddlePolygon.Boundary
open scoped Classical

structure Original where
  region : Set (ℝ × ℝ)
  polygon : Outline region
  start : polygon.Vertex
  frame : Placement

namespace Original
variable (A : Original)
abbrev Edge := A.polygon.Index A.start
abbrev side (i : A.Edge) := A.polygon.namedSide A.start 0 i
def angle (i : A.Edge) (b : Bool) := if b then i+1 else i-1
def corner (i : A.Edge) (b : Bool) : Point :=
  let v := (A.polygon.labels A.start (if b then i+1 else i)).val
  A.frame.f (v.1,v.2,0)
def front : Set Point := {P | ∃ z ∈ A.region, A.frame.f (z.1,z.2,0) = P}
def foot (i : A.Edge) : Set Point := {P | ∃ z ∈ A.region,
  (A.side i).slack z.1 z.2 0 = 0 ∧ A.frame.f (z.1,z.2,0) = P}

theorem angle_inj (i : A.Edge) : Function.Injective (A.angle i) := by
  have ne : i-1 ≠ i+1 := by
    intro e
    have h := congrArg (A.polygon.labels A.start) e
    rw [A.polygon.labels_prev,A.polygon.labels_next] at h
    exact A.polygon.distinct _ h
  rintro (_|_) (_|_) e
  · rfl
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · rfl

theorem angle_ne (i : A.Edge) (b : Bool) : (A.side i).det (A.side (A.angle i b)) ≠ 0 := by
  obtain ⟨δ,hδ,hm⟩ := A.polygon.tolerance
  let C := A.polygon.namedCorners A.start (hm δ ⟨hδ,le_rfl⟩) 0
  cases b
  · exact abs_pos.mp (hδ.trans_le (C.l i).angle)
  · exact abs_pos.mp (hδ.trans_le (C.r i).angle)

structure Pair (A B : Original) (J : Joint) where
  i : A.Edge
  j : B.Edge
  ends : Equiv.Perm Bool
  left : ∀ P, xy (J.frame (A.frame.f P)) = sectionAt (A.side i) P
  right : ∀ P, xy (J.frame (B.frame.f P)) = inLeaf J.start (sectionAt (B.side j) P).1 P.2.2
  matching : ∀ b, A.corner i b = B.corner j (ends b)

namespace Pair
variable {A B : Original} {J : Joint} (F : Pair A B J)
def near (b : Bool) := A.angle F.i b
def far (b : Bool) := B.angle F.j (F.ends b)
theorem far_inj : Function.Injective F.far := (B.angle_inj _).comp F.ends.injective
def transmit (b : Bool) : Transmission where
  hinge := A.side F.i
  incoming := A.side (F.near b)
  other := B.side F.j
  outgoing := B.side (F.far b)
  parentAngle := A.angle_ne _ _
  childAngle := B.angle_ne _ _
  ψ := J.start
  initial := J.initial
end Pair
end Original

structure Blueprint (ι : Type) where
  panel : ι → Original
  hub : ι
  spare : (panel hub).Edge
  edge : ι → ι → Prop
  parent : ∀ j, j ≠ hub → ∃ i, edge i j
  unique : ∀ i k j, edge i j → edge k j → i = k
  joint : ι → Joint
  path : ι → List Joint
  root : path hub = []
  path_eq : ∀ i j, edge i j → path j = joint j :: path i
  pair : ∀ i j, edge i j → (panel i).Pair (panel j) (joint j)
  hinge : ∀ i, (panel i).Edge → Option ι
  pHinge : ∀ i j h, hinge i (pair i j h).i = some j
  cHinge : ∀ i j h, hinge j (pair i j h).j = some j
  pFree : ∀ i j h b, hinge i ((pair i j h).near b) = none
  cFree : ∀ i j h b, hinge j ((pair i j h).far b) = none
  bridge : hinge hub spare = none

namespace Blueprint
variable {ι : Type} (R : Blueprint ι)
abbrev Slot := Σ i, (R.panel i).Edge

def inherits (i : ι) (e : (R.panel i).Edge) (j : ι) :=
  ∃ h : R.edge j i, ∃ b, (R.pair j i h).far b = e

def source (i : ι) (e : (R.panel i).Edge) : Option (R.Slot × Transmission) :=
  if h : ∃ j, R.inherits i e j then
    let j := h.choose
    let k := h.choose_spec.choose
    let b := h.choose_spec.choose_spec.choose
    some (⟨j,(R.pair j i k).near b⟩,(R.pair j i k).transmit b)
  else none

theorem source_eq {i j : ι} (h : R.edge i j) (b : Bool) :
    R.source j ((R.pair i j h).far b) =
      some (⟨i,(R.pair i j h).near b⟩,(R.pair i j h).transmit b) := by
  have hx : ∃ a, R.inherits j ((R.pair i j h).far b) a := ⟨i,h,b,rfl⟩
  rw [source,dite_eq_left hx]
  suffices ∀ a k d, (R.pair a j k).far d = (R.pair i j h).far b →
      (some (⟨a,(R.pair a j k).near d⟩,(R.pair a j k).transmit d) : Option (R.Slot × Transmission)) =
        some (⟨i,(R.pair i j h).near b⟩,(R.pair i j h).transmit b) from
    this _ _ _ hx.choose_spec.choose_spec.choose_spec
  intro a k d eq
  obtain rfl := R.unique a i j k h
  obtain rfl := (R.pair _ _ k).far_inj eq
  rfl

theorem root_free (e : (R.panel R.hub).Edge) : R.source R.hub e = none := by
  apply dite_eq_right
  rintro ⟨j,h,_⟩
  have eq := R.path_eq j _ h
  rw [R.root] at eq
  contradiction

def offsets : Prescriptions R.Slot where
  level x := (R.path x.1).length
  source x := R.source x.1 x.2
  down := by
    rintro ⟨i,e⟩ j X h
    simp only [source] at h
    split at h
    · rename_i he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have eq := R.path_eq _ _ he.choose_spec.choose
      simp only [eq,List.length_cons]
      exact Nat.lt_succ_self _
    · contradiction

def value (μ : ℝ) (i : ι) (k : (R.panel i).Edge) : ℝ :=
  match R.hinge i k with
  | none => R.offsets.shift ⟨i,k⟩ μ
  | some j => -inset (R.joint j).start (depth μ) (depth μ)

theorem root_value {k : (R.panel R.hub).Edge} (h : R.hinge R.hub k = none) (μ : ℝ) :
    R.value μ R.hub k = width μ := by
  rw [value,h]
  exact R.offsets.unprescribed (i := ⟨_,k⟩) (R.root_free k) μ

theorem propagate {i j : ι} (h : R.edge i j) (b : Bool) (μ : ℝ) :
    R.value μ j ((R.pair i j h).far b) =
      ((R.pair i j h).transmit b).send
        (inset (R.joint j).start (depth μ) (depth μ)) (R.value μ i ((R.pair i j h).near b)) := by
  rw [value,value,R.pFree,R.cFree]
  exact R.offsets.transmitted (i := ⟨j,_⟩) (j := ⟨i,_⟩) (R.source_eq h b) μ

end Blueprint
#print axioms Blueprint.offsets
#print axioms Blueprint.propagate
end SaddleShell.DividerMotion
