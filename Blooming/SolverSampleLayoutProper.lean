import SolverSampleLayoutPanel
import SolverSampleLayoutAffine
import SolverSpineAngle

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

variable {u : ℕ → Pt} {hull : Set Pt}

theorem nonzero (h : 0 < n) (p : Geometry u d n hull) (x : Tile d n) :
    det d (SaddleKin.point (u (indices x).a)) (SaddleKin.point (u (indices x).b))
      (SaddleKin.point (u (indices x).c)) < 0 := by
  obtain ⟨a,b,c⟩ := valid h x
  exact all d _ p.edges ⟨_,(a.trans b).trans c⟩ ⟨_,b.trans c⟩ ⟨_,c⟩ a b

theorem size_test {f : Face}
    (z : det d (SaddleKin.point f.apex) (SaddleKin.point f.lo) (SaddleKin.point f.hi) ≠ 0) :
    0 < Book.Spine.size f := by
  let t := Book.Spine.wedge (Book.Spine.edge f) (Book.Spine.radial f)
  have e : t.2.2 ≠ 0 := by
    intro g
    apply z
    cases d <;> simp only [t,Book.Spine.wedge,Book.Spine.edge,Book.Spine.radial,
      Prod.fst_sub,Prod.snd_sub,det,Side.base,projected,SaddleKin.point,
      SaddleKin.cross,SaddleKin.sub] at g ⊢ <;> linarith only [g]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg t.1) (mul_self_nonneg t.2.1))
    (mul_self_pos.mpr e)

theorem proper (h : 0 < n) (p : Geometry u d n hull) (x : Tile d n) :
    0 < Book.Spine.size (face u x) := by
  apply size_test (d:=d)
  have z := (nonzero h p x).ne
  cases x with
  | cap i l w =>
    cases d with
    | left => exact z
    | right => rw [exchange]; exact neg_ne_zero.mpr z
  | wing i =>
    rw [exchange,cycle]
    exact neg_ne_zero.mpr z
  | bar i =>
    rw [cycle,cycle]
    exact z
  | lip e =>
    rw [exchange,cycle]
    exact neg_ne_zero.mpr z

theorem line_of_arc {m : ℕ} {v : Fin m → Pt} {L R : Set Pt}
    (z : strict d v) (g : Arc v L R) :
    ∃ a b, ∀ p ∈ L ∩ R, p ∈ convexHull ℝ ({a,b} : Set Pt) := by
  obtain ⟨a,b,k,_,_,l,r⟩ := g
  refine ⟨v a,v b,?_⟩
  rintro p ⟨s,t⟩
  obtain ⟨i,e,o⟩ := l p s
  obtain ⟨j,f,w,y⟩ := r p t
  have he : turn d v a b p = 0 := by
    rcases w.eq_or_lt with rfl|w
    · rw [f,zeroA]
    rcases y.eq_or_lt with rfl|y
    · rw [f,zeroB]
    have h : 0 < turn d v a b p := f.symm ▸ inward d v z w y
    rw [e] at h ⊢
    rcases o with u|u
    · rcases u.eq_or_lt with rfl|u
      · exact zeroA _ _
      exact ((outward d v z k (.inl u)).not_ge h.le).elim
    rcases u.eq_or_lt with rfl|u
    · exact zeroB _ _
    exact ((outward d v z k (.inr u)).not_ge h.le).elim
  rw [e] at he ⊢
  apply subset_convexHull ℝ
  rcases two_only d v z k he with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem unique (h : 0 < n) (p : Geometry u d n hull) {x y : Tile d n}
    (s : vertices (face u x) ⊆ vertices (face u y)) : y = x := by
  by_contra ne
  have v : ∃ a b, ∀ z ∈ vertices (face u x), z ∈ convexHull ℝ ({a,b} : Set Pt) := by
    rcases separate x y with e|e|e
    · exact (ne e.symm).elim
    · obtain ⟨a,b,r⟩ := line_of_arc (all d _ p.edges) (arc u h e)
      exact ⟨a,b,fun z m => r z ⟨m,s m⟩⟩
    obtain ⟨a,b,r⟩ := line_of_arc (all d _ p.edges) (arc u h e)
    exact ⟨a,b,fun z m => r z ⟨s m,m⟩⟩
  obtain ⟨a,b,w⟩ := v
  rw [labels] at w
  exact (nonzero h p x).ne
    (collinear d (w _ (.inl rfl)) (w _ (.inr (.inl rfl))) (w _ (.inr (.inr rfl))))

#print axioms proper
#print axioms unique
end Layout
end TriangleTree.Book.Clear.Order
