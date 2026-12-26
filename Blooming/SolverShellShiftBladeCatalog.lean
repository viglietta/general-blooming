import SolverShellShiftBladeOrder
import SolverShellShiftCatalog

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 350000

abbrev Tap (J : Type) := Bool ⊕ J × Bool
variable {J : Type} {r : ℝ} (D : Strip r J)

def kept : Tap J → Prop
  | .inl _ => True
  | .inr (j,b) => D.keep j b

def location : Tap J → Point
  | .inl b => if b then D.joint (-(1/2)) else D.joint (1/2)
  | .inr (j,b) => D.sampleAt j b

def prior : Tap J → Tap J → Prop
  | .inl b, .inl c => b = false ∧ c = true
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr (j,b), .inr (k,c) => D.precedes j b k c

private theorem location_valid (a : Tap J) (h : D.kept a) :
    D.location a ∈ D.sampledPolygon.poly.verts := by
  rw [D.sampled_corners,D.sample_set]
  rcases a with (_|_)|⟨j,(_|_)⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨j,.inl ⟨h,rfl⟩⟩)
  · exact .inr (.inr ⟨j,.inr ⟨h,rfl⟩⟩)

private theorem location_cover (v : D.sampledPolygon.poly.Vertex) :
    ∃ a, D.kept a ∧ D.location a = v.val := by
  rcases D.sample_set.mp (D.sampled_vertex v) with h|h|⟨j,h|h⟩
  · exact ⟨.inl false,trivial,h.symm⟩
  · exact ⟨.inl true,trivial,h.symm⟩
  · exact ⟨.inr (j,false),h.1,h.2.symm⟩
  · exact ⟨.inr (j,true),h.1,h.2.symm⟩

private theorem location_unique (a b : Tap J) (u : D.kept a) (v : D.kept b)
    (h : D.location a = D.location b) : a = b := by
  rcases a with c|⟨j,c⟩ <;> rcases b with d|⟨k,d⟩
  · cases c <;> cases d
    · rfl
    · exact (D.joint_ne h).elim
    · exact (D.joint_ne h.symm).elim
    · rfl
  · cases c
    · exact (D.sample_off (j:=k) (b:=d) v (w:=1/2) (by norm_num) h.symm).elim
    · exact (D.sample_off (j:=k) (b:=d) v (w:=-(1/2)) (by norm_num) h.symm).elim
  · cases d
    · exact (D.sample_off (j:=j) (b:=c) u (w:=1/2) (by norm_num) h).elim
    · exact (D.sample_off (j:=j) (b:=c) u (w:=-(1/2)) (by norm_num) h).elim
  obtain ⟨rfl,rfl⟩ := D.sample_inj (j:=j) (k:=k) (b:=c) (c:=d) u v h
  rfl

private def tapVertex (a : Tap J) (h : D.kept a) : D.sampledPolygon.poly.Vertex :=
  ⟨_,D.location_valid a h⟩

private theorem start : D.tapVertex (.inl false) trivial = D.sampledPolygon.edge :=
  Subtype.ext D.sampledPolygon.left.symm

private theorem second :
    D.tapVertex (.inl true) trivial = D.sampledPolygon.poly.next D.sampledPolygon.edge :=
  Subtype.ext D.sampledPolygon.right.symm

private theorem clear {j : J} {c : Bool} (h : D.keep j c) :
    D.tapVertex (.inr (j,c)) h ≠ D.sampledPolygon.edge ∧
    D.tapVertex (.inr (j,c)) h ≠ D.sampledPolygon.poly.next D.sampledPolygon.edge := by
  constructor
  · exact fun e => D.sample_off h (w:=1/2) (by norm_num)
      ((congrArg Subtype.val e).trans D.sampledPolygon.left)
  exact fun e => D.sample_off h (w:=-(1/2)) (by norm_num)
    ((congrArg Subtype.val e).trans D.sampledPolygon.right)

private theorem first_ord {j : J} {c : Bool} (h : D.keep j c) (b : Bool) :
    D.sampledPolygon.poly.ordinal D.sampledPolygon.edge (D.tapVertex (.inl b) trivial) <
    D.sampledPolygon.poly.ordinal D.sampledPolygon.edge (D.tapVertex (.inr (j,c)) h) := by
  obtain ⟨a,d⟩ := D.clear h
  cases b
  · rw [D.start,Outline.ordinal_base]
    exact Outline.ordinal_pos _ _ a
  rw [D.second]
  exact (Outline.ordinal_order _ _ (Outline.edge_next _ _).diff.symm a).mpr
    ((Outline.edge_next _ _).support _ a.symm d.symm)

private theorem ordered (a b : Tap J) (u : D.kept a) (v : D.kept b) :
    D.prior a b ↔
    D.sampledPolygon.poly.ordinal D.sampledPolygon.edge (D.tapVertex a u) <
    D.sampledPolygon.poly.ordinal D.sampledPolygon.edge (D.tapVertex b v) := by
  rcases a with c|⟨j,c⟩ <;> rcases b with d|⟨k,d⟩
  · have z : D.sampledPolygon.poly.ordinal D.sampledPolygon.edge
        (D.tapVertex (.inl false) trivial) <
        D.sampledPolygon.poly.ordinal D.sampledPolygon.edge (D.tapVertex (.inl true) trivial) := by
      rw [D.start,D.second,Outline.ordinal_base]
      exact Outline.ordinal_pos _ _ (Outline.edge_next _ _).diff.symm
    cases c <;> cases d
    · simp [prior]
    · exact iff_of_true ⟨rfl,rfl⟩ z
    · exact iff_of_false (by simp [prior]) z.not_gt
    · simp [prior]
  · exact iff_of_true trivial (D.first_ord (j:=k) (c:=d) v c)
  · exact iff_of_false id (D.first_ord (j:=j) (c:=c) u d).not_gt
  obtain ⟨a,b⟩ := D.clear (j:=j) (c:=c) u
  obtain ⟨e,f⟩ := D.clear (j:=k) (c:=d) v
  rw [Outline.ordinal_order _ _ a e,D.sampledPolygon.signed_order a b e f]
  exact D.precedes_iff (j:=j) (b:=c) (k:=k) (c:=d) u v

def catalog : D.sampledPolygon.poly.Catalog D.sampledPolygon.edge (Tap J) :=
  ⟨D.kept,D.location,D.prior,D.location_valid,D.location_cover,D.location_unique,D.ordered⟩

#print axioms catalog
end FreeNet.Distributed.Twelve.Strip
