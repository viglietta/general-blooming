import DividerSpineHull

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 750000

variable {K : Set Point} (P : Outline K) {a b : Point}

def Consecutive (a b : Point) := ∃ i : P.Vertex, i.val = a ∧ (P.next i).val = b

theorem vertex_not_between (i : P.Vertex) (ha : a ∈ K) (hb : b ∈ K)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t=1)
    (e : i.val = s • a + t • b) : i.val = a ∨ i.val = b := by
  by_contra! ne
  have cv : Convex ℝ K := P.hull ▸ convex_convexHull ℝ (P.verts : Set Point)
  have eq : convexHull ℝ (K \ {i.val}) = K := by
    apply Set.Subset.antisymm (convexHull_min Set.sdiff_subset cv)
    intro x hx
    by_cases he : x = i.val
    · rw [he]
      have l : a ∈ K \ {i.val} := ⟨ha,ne.1.symm⟩
      have m : b ∈ K \ {i.val} := ⟨hb,ne.2.symm⟩
      have z := (convex_convexHull ℝ _) (subset_convexHull ℝ _ l)
        (subset_convexHull ℝ _ m) hs ht h
      rwa [← e] at z
    · exact subset_convexHull ℝ _ ⟨hx,he⟩
  exact (P.mandatory eq i).2 rfl

def coord (s : Bool) (x : Point) : ℝ := if s then x.2 else x.1

def Form.normal (F : Form) (s : Bool) := if s then -F.a else F.b

theorem Form.turn_eq (F : Form) (s : Bool) (fa : F.val a = 0) (fb : F.val b = 0) (z : Point) :
    F.normal s * turn a b z = (coord s b - coord s a)*F.val z := by
  unfold Form.val at *
  cases s <;> simp only [Form.normal,coord,turn,ite_true,Bool.false_eq_true,ite_false]
  · linear_combination (z.1-b.1)*fa + (a.1-z.1)*fb
  · linear_combination (z.2-b.2)*fa + (a.2-z.2)*fb

theorem Form.identify (F : Form) (s : Bool) (n : F.normal s ≠ 0)
    (e : F.val a = F.val b) (f : coord s a = coord s b) : a = b := by
  unfold Form.val at e
  cases s <;> simp only [Form.normal,coord,ite_true,Bool.false_eq_true,ite_false] at n f
  · rw [f] at e
    exact Prod.ext f (mul_left_cancel₀ n (by linarith))
  · rw [f] at e
    exact Prod.ext (mul_left_cancel₀ (neg_ne_zero.mp n) (by linarith)) f

theorem actual_edge (F : Form) (s : Bool)
    (ha : a ∈ K) (hb : b ∈ K) (fa : F.val a = 0) (fb : F.val b = 0)
    (ab : coord s a < coord s b) (n : F.normal s ≠ 0)
    (side : ∀ z ∈ K, 0 ≤ F.val z)
    (ends : ∀ z ∈ K, F.val z = 0 → coord s z ∈ Set.Icc (coord s a) (coord s b)) :
    (0 < F.normal s → Consecutive P a b) ∧ (F.normal s < 0 → Consecutive P b a) := by
  have ne : a ≠ b := fun e => ab.ne (congrArg (coord s) e)
  have strict (i : P.Vertex) (u : i.val ≠ a) (v : i.val ≠ b) : 0 < F.val i.val := by
    rcases (side _ (P.mem i)).eq_or_lt with e|h
    · have m := ends _ (P.mem i) e.symm
      obtain ⟨x,y,hx,hy,h,eq⟩ := weighted m.1 m.2
      have z : i.val = x • a + y • b := by
        apply F.identify s n
        · rw [F.along h,fa,fb,← e]; ring
        · cases s <;> exact eq.symm
      exact ((vertex_not_between P i ha hb x y hx hy h z).elim u v).elim
    exact h
  constructor
  · intro pos
    apply P.exposed ha hb ne
    intro i
    by_cases u : i.val = a
    · exact .inl u
    by_cases v : i.val = b
    · exact .inr (.inl v)
    right; right
    apply pos_of_mul_pos_right _ pos.le
    rw [F.turn_eq s fa fb]
    exact mul_pos (sub_pos.mpr ab) (strict i u v)
  · intro neg
    apply P.exposed hb ha ne.symm
    intro i
    by_cases v : i.val = b
    · exact .inl v
    by_cases u : i.val = a
    · exact .inr (.inl u)
    right; right
    apply pos_of_mul_pos_right _ (neg_nonneg.mpr neg.le)
    rw [neg_mul,F.turn_eq s fb fa,← neg_mul,neg_sub]
    exact mul_pos (sub_pos.mpr ab) (strict i u v)

#print axioms actual_edge
end FreeNet.Distributed.DividerSpine
