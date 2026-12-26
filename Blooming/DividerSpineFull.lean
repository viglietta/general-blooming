import DividerSpineForms
import PolygonRootSupport

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open DividerTree (Support)
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 900000
variable {q : ℕ} {C D : Chain} {u v : ℝ} {p : Support q}

def region (A : Cuts C q) (B : Cuts D q) (p : Support q) : Set Point :=
  {x | Panel A B p x.1 x.2}

variable (A : Cuts C q) (B : Cuts D q)

theorem region_eq (p : Support q) :
    region A B p = ⋂ a, {x | 0 ≤ (test A B p a).val x} := by
  ext x
  rw [Set.mem_iInter]
  exact panel_iff A B

theorem region_convex (p : Support q) : Convex ℝ (region A B p) := by
  rw [region_eq]
  intro x hx y hy s t hs ht hst
  apply Set.mem_iInter.mpr
  intro a
  change 0 ≤ (test A B p a).val (s • x + t • y)
  rw [Form.along _ hst]
  exact add_nonneg (mul_nonneg hs (Set.mem_iInter.mp hx a)) (mul_nonneg ht (Set.mem_iInter.mp hy a))

theorem region_compact (p : Support q) : IsCompact (region A B p) := by
  have c : IsClosed (region A B p) := by
    rw [region_eq]
    exact isClosed_iInter (fun _ => isClosed_le continuous_const (Form.cont _))
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=((-2,-2):Point)) (b:=((2,2):Point))) c
  rintro ⟨x,y⟩ h
  have a : C.side x y := h.1.1
  have b : D.side y x := h.1.2.1
  change (-2 ≤ x ∧ -2 ≤ y) ∧ x ≤ 2 ∧ y ≤ 2
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [C.side_min a,D.side_min b,C.side_max a,D.side_max b,
      C.start_bounds,D.start_bounds,C.last_bounds,D.last_bounds]

theorem frontier_test {x : Point} (h : x ∈ region A B p) (he : x ∉ interior (region A B p)) :
    ∃ a, (test A B p a).val x = 0 := by
  rw [region_eq] at h
  by_contra! bad
  let U := ⋂ a, {z | 0 < (test A B p a).val z}
  have op : IsOpen U := isOpen_iInter_of_finite (fun _ =>
    isOpen_lt continuous_const (Form.cont _))
  have sub : U ⊆ region A B p := by
    rw [region_eq]
    exact Set.iInter_mono fun a z hz => (show 0 < (test A B p a).val z from hz).le
  exact he (interior_maximal sub op (Set.mem_iInter.mpr
    (fun a => lt_of_le_of_ne (Set.mem_iInter.mp h a) (bad a).symm)))

theorem full_triangle {K : Set Point} (cv : Convex ℝ K)
    {x y z : Point} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (ne : x ≠ y) (F : Form) (a : F.val x = 0) (b : F.val y = 0) (c : F.val z ≠ 0) :
    (interior K).Nonempty := by
  have area : turn x y z ≠ 0 := by
    intro e
    apply c
    have sep : y.1-x.1 ≠ 0 ∨ y.2-x.2 ≠ 0 := by
      by_contra! w
      exact ne (Prod.ext (sub_eq_zero.mp w.1).symm (sub_eq_zero.mp w.2).symm)
    unfold turn at e
    unfold Form.val at a b ⊢
    rcases sep with h|h
    · apply mul_left_cancel₀ h
      linear_combination (y.1-z.1)*a + (z.1-x.1)*b + F.b*e
    · apply mul_left_cancel₀ h
      linear_combination (y.2-z.2)*a + (z.2-x.2)*b - F.a*e
  rcases area.lt_or_gt with neg|pos
  · exact Root.triangle_interior cv hx hz hy (by rw [Boundary.flip]; linarith)
  · exact Root.triangle_interior cv hx hy hz pos

theorem full_hub (eq : C.w = D.w) : (interior (region A B none)).Nonempty := by
  have h : (9/10,8/10) ∈ region A B none := by
    obtain ⟨p,h⟩ := (partition A B).mp (C.bridge_corner D)
    rwa [hub_bridge A B h (by norm_num)] at h
  have g : (8/10,9/10) ∈ region A B none := by
    obtain ⟨p,h⟩ := (partition A B).mp ((C.flip D eq).mpr (D.bridge_corner C))
    rwa [hub_bridge A B h (by norm_num)] at h
  have a : (C.lo 0,C.start) ∈ region A B none := by
    obtain ⟨p,h⟩ := (partition A B).mp (C.front_corner D)
    rwa [hub_long A B eq h (by simp [Chain.long])] at h
  apply full_triangle (region_convex A B _) h g a (by norm_num)
    (test A B none (.inr true))
  · rw [test_bridge]; norm_num
  · rw [test_bridge]; norm_num
  · rw [test_bridge]; linarith [C.start_box,C.start_bounds]

def Chain.crossAt (C : Chain) (x : ℝ) := -x / C.T

theorem Chain.crossAt_mul (C : Chain) (x : ℝ) : -C.T*C.crossAt x = x := by
  have h := C.T_pos.ne'
  unfold crossAt
  field_simp

theorem first_after (i : Fin q) (j : Fin q) : j.val < i.val+1 ↔ A.mark j < A.mark i+1 := by
  rw [Nat.lt_succ_iff,Nat.lt_succ_iff,A.sorted.le_iff_le]
  rfl

theorem full_left (i : Fin q) : (interior (region A B (some (false,i)))).Nonempty := by
  let m := A.mark i
  let left := fun u => (u,C.crossAt (C.cut m u))
  let z := C.lo (m+1)
  let w := C.crossAt (C.rail (m+1) z)
  have hi : m < C.n := A.within i
  have onEdge (u) (hu : u ∈ Set.Icc (mid m) (C.exit m)) :
      left u ∈ region A B (some (false,i)) :=
    ((left_edge A B i).mpr ⟨C.crossAt_mul _,hu⟩).2
  have g := (C.exit_range hi).1
  have x := onEdge (mid m) ⟨le_rfl,g.le⟩
  have y := onEdge (C.exit m) ⟨g.le,le_rfl⟩
  have a : C.Attached (m+1) (-C.T*w) z :=
    ⟨⟨le_rfl,(C.lo_lt_hi _).le⟩,C.crossAt_mul _⟩
  have b : (z,w) ∈ region A B (some (false,i)) :=
    (left_owner A B hi a (p:=some (false,i)) (first_after A i) rfl).mpr rfl
  refine full_triangle (region_convex A B _) x y b
    (fun h => g.ne (congrArg Prod.fst h)) (A.divider i) ?_ ?_ ?_
  · unfold left
    rw [Cuts.divider_val,Cuts.gap,C.crossAt_mul]; exact sub_self _
  · unfold left
    rw [Cuts.divider_val,Cuts.gap,C.crossAt_mul]; exact sub_self _
  · rw [Cuts.divider_val]
    exact A.disjoint_hinge a hi i

theorem full_right (eq : C.w = D.w) (i : Fin q) :
    (interior (region A B (some (true,i)))).Nonempty := by
  let m := B.mark i
  let right := fun u => (D.crossAt (D.cut m u),u)
  let z := D.lo (m+1)
  let w := D.crossAt (D.rail (m+1) z)
  have hi : m < D.n := B.within i
  have onEdge (v) (hv : v ∈ Set.Icc (mid m) (D.exit m)) :
      right v ∈ region A B (some (true,i)) :=
    ((right_edge A B i eq).mpr ⟨D.crossAt_mul _,hv⟩).2
  have g := (D.exit_range hi).1
  have x := onEdge (mid m) ⟨le_rfl,g.le⟩
  have y := onEdge (D.exit m) ⟨g.le,le_rfl⟩
  have a : D.Attached (m+1) (-D.T*w) z :=
    ⟨⟨le_rfl,(D.lo_lt_hi _).le⟩,D.crossAt_mul _⟩
  have b : (w,z) ∈ region A B (some (true,i)) :=
    (right_owner A B eq hi a (p:=some (true,i)) (first_after B i) rfl).mpr rfl
  refine full_triangle (region_convex A B _) x y b
    (fun h => g.ne (congrArg Prod.snd h)) (B.divider i).swap ?_ ?_ ?_
  · unfold right
    rw [Form.swap_val,Cuts.divider_val,Cuts.gap,D.crossAt_mul]; exact sub_self _
  · unfold right
    rw [Form.swap_val,Cuts.divider_val,Cuts.gap,D.crossAt_mul]; exact sub_self _
  · rw [Form.swap_val,Cuts.divider_val]
    exact B.disjoint_hinge a hi i

theorem region_full (eq : C.w = D.w) (p : Support q) : (interior (region A B p)).Nonempty := by
  rcases p with _|⟨_|_,i⟩
  · exact full_hub A B eq
  · exact full_left A B i
  · exact full_right A B eq i

#print axioms frontier_test
#print axioms region_full
end FreeNet.Distributed.DividerSpine
