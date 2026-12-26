import SolverBookBridgeSpin
import SolverBookBridgeSpatial

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

variable {P : Point} {l : Layer}

def fits (S t : ℝ) : Layer → Point → Prop
  | .front, P => P.2.1 = 0
  | .back, P => Dock.back S t P
  | .side, P => ∃ r ∈ UnitRange, P.1 = r*S ∧ P.2.1 = r*t

theorem usable (e : fits S t l P) : allowed S t P := by
  cases l
  · exact .inl e
  · exact .inr (.inl e)
  obtain ⟨r,y,a,b⟩ := e
  rcases y.1.eq_or_lt with k|k
  · subst r
    exact .inl (by simpa using b)
  rcases y.2.eq_or_lt with q|q
  · subst r
    exact .inr (.inl ⟨by simpa using b,by simpa using a.le⟩)
  exact .inr (.inr ⟨r,⟨k,q⟩,a,b⟩)

theorem at_point (h : 0 < S) (k : 0 < t) (e : fits S t l P) (u : ℝ) :
    (pose S t l u).f P = Dock.last S t P u := by
  cases l
  · exact (Dock.fixed e S t u).symm
  · exact pose_rear k e.1 _ _
  obtain ⟨r,y,a,b⟩ := e
  exact pose_side h k y a b u

theorem all_points (S t : ℝ) (l : Layer) : Convex ℝ {q | fits S t l q} := by
  intro A k B m a b h e y
  cases l
  · change A.2.1 = 0 at k
    change B.2.1 = 0 at m
    change (a • A + b • B).2.1 = 0
    simp [k,m]
  · change Dock.back S t A at k
    change Dock.back S t B at m
    change Dock.back S t (a • A + b • B)
    constructor
    · simp [k.1,m.1,← add_mul,y]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left k.2 h)
      (mul_le_mul_of_nonneg_left m.2 e)).trans_eq (by rw [← add_mul,y,one_mul])
  change fits S t .side A at k
  change fits S t .side B at m
  obtain ⟨p,u,a₁,a₂⟩ := k
  obtain ⟨q,v,b₁,b₂⟩ := m
  change fits S t .side (a • A + b • B)
  refine ⟨a*p+b*q,⟨add_nonneg (mul_nonneg h u.1) (mul_nonneg e v.1),?_⟩,?_,?_⟩
  · exact (add_le_add (mul_le_of_le_one_right h u.2)
      (mul_le_of_le_one_right e v.2)).trans_eq y
  · simp [a₁,b₁,add_mul,mul_assoc]
  simp [a₂,b₂,add_mul,mul_assoc]

open Deform (Allowed total place)
variable {α : Type} [Fintype α] {K : Set (Set α)} {q : α → Point}

def covered (S t : ℝ) (K : Set (Set α)) (q : α → Point) :=
  ∀ z ∈ K, ∃ l, ∀ i ∈ z, fits S t l (q i)

theorem sum_motion (h : 0 < S) (k : 0 < t) (b : covered S t K q) {m : α → ℝ}
    (n : Allowed K m) (y : total m = 1) :
    allowed S t (place q m) ∧
    ∀ u, place (fun i => Dock.last S t (q i) u) m = Dock.last S t (place q m) u := by
  obtain ⟨z,w,g⟩ := n.localize
  obtain ⟨l,f⟩ := b _ w
  let A := Finset.univ.filter (fun i => i ∈ z)
  have r (i) (j : i ∈ Finset.univ) (o : i ∉ A) : m i = 0 :=
    g i (fun v => o (Finset.mem_filter.mpr ⟨j,v⟩))
  have one : ∑ i ∈ A, m i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) r).trans y
  have e : ∑ i ∈ A, m i • q i = place q m :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i j o => by rw [r i j o,zero_smul]
  have a : fits S t l (place q m) := by
    rw [← e]
    exact (all_points S t l).sum_mem (fun i _ => n.pos i) one
      (fun i j => f i (Finset.mem_filter.mp j).2)
  refine ⟨usable a,fun u => ?_⟩
  rw [← at_point h k a,← Development.Frame.sum (pose S t l u) y]
  unfold place
  apply Finset.sum_congr rfl
  intro i _
  by_cases v : i ∈ z
  · rw [Function.comp_apply,at_point h k (f i v)]
  simp [g i v]

#print axioms sum_motion
end TriangleTree.Book.BridgeMotion
