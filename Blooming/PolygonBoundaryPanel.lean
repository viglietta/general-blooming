import PolygonBoundarySides
import ShellRim

noncomputable section
namespace SaddlePolygon.Boundary.Outline
open SaddleShell (Side Panel Corner Corners cell)
variable {K : Set Point} (P : Outline K)

def len (i : P.Vertex) := Real.sqrt (((P.next i).val.1-i.val.1)^2+((P.next i).val.2-i.val.2)^2)

theorem len_pos (i : P.Vertex) : 0 < P.len i := by
  apply Real.sqrt_pos.mpr
  have h := (P.edge_next i).diff
  by_cases e : i.val.1 = (P.next i).val.1
  · have u := sub_ne_zero.mpr (show (P.next i).val.2 ≠ i.val.2 from
      fun eq => h (Subtype.ext (Prod.ext e eq.symm)))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero u)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e))) (sq_nonneg _)

def side (shift : P.Vertex → ℝ) (i : P.Vertex) : Side where
  a := ((P.next i).val.2-i.val.2)/P.len i
  b := (i.val.1-(P.next i).val.1)/P.len i
  h := (((P.next i).val.2-i.val.2)*i.val.1+(i.val.1-(P.next i).val.1)*i.val.2)/P.len i
  shift := shift i
  unit := by
    have h := P.len_pos i
    have he : (P.len i)^2 = ((P.next i).val.1-i.val.1)^2+((P.next i).val.2-i.val.2)^2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    field_simp
    linarith

theorem slack_formula (shift : P.Vertex → ℝ) (i : P.Vertex) (z : Point) :
    (P.side shift i).slack z.1 z.2 0 = turn i.val (P.next i).val z / P.len i := by
  simp only [Side.slack,side,turn,zero_mul,add_zero]
  ring

theorem det_formula (shift : P.Vertex → ℝ) (i : P.Vertex) :
    (P.side shift i).det (P.side shift (P.next i)) =
      turn i.val (P.next i).val (P.next (P.next i)).val / (P.len i * P.len (P.next i)) := by
  simp only [Side.det,side,turn,div_eq_mul_inv,mul_inv_rev]
  ring

theorem det_pos (shift : P.Vertex → ℝ) (i : P.Vertex) :
    0 < (P.side shift i).det (P.side shift (P.next i)) := by
  rw [P.det_formula]
  have h : i ≠ P.next (P.next i) := by simpa using P.distinct (P.next i)
  exact div_pos ((P.edge_next i).support _ h (P.edge_next (P.next i)).diff)
    (mul_pos (P.len_pos _) (P.len_pos _))

theorem front (shift : P.Vertex → ℝ) (z : Point) :
    (z.1,z.2,(0:ℝ)) ∈ cell (P.side shift) ↔ z ∈ K := by
  rw [P.hull_iff]
  constructor
  · intro h i
    have u := h.2 i
    rw [P.slack_formula] at u
    simpa using (le_div_iff₀ (P.len_pos i)).mp u
  · intro h
    refine ⟨⟨le_rfl,zero_le_one⟩,fun i => ?_⟩
    rw [P.slack_formula]
    exact div_nonneg (h i) (P.len_pos _).le

theorem away (shift : P.Vertex → ℝ) (i k : P.Vertex) (ik : i ≠ k) (pk : P.prev i ≠ k) :
    0 < (P.side shift k).slack i.val.1 i.val.2 0 := by
  rw [P.slack_formula]
  exact div_pos ((P.edge_next k).support _ ik.symm (fun eq =>
    pk (by rw [← eq,P.prev_next]))) (P.len_pos _)

structure Margin (μ : ℝ) : Prop where
  small : μ ∈ Set.Ioo (0:ℝ) (1/100)
  angle : ∀ i : P.Vertex, μ ≤ (P.side 0 i).det (P.side 0 (P.next i))
  strict : ∀ i k : P.Vertex, i ≠ k → P.prev i ≠ k → μ ≤ (P.side 0 k).slack i.val.1 i.val.2 0

theorem tolerance : ∃ δ > (0:ℝ), ∀ μ ∈ Set.Ioc (0:ℝ) δ, P.Margin μ := by
  classical
  let gap (w : P.Vertex × P.Vertex) :=
    if w.1 = w.2 ∨ P.prev w.1 = w.2 then (P.side 0 w.1).det (P.side 0 (P.next w.1))
    else (P.side 0 w.2).slack w.1.val.1 w.1.val.2 0
  have pos (w) : 0 < gap w := by
    unfold gap
    split
    · exact P.det_pos _ _
    · rename_i h
      exact P.away _ _ _ (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  obtain ⟨i⟩ := P.inhabited
  obtain ⟨w,_,mn⟩ := Finset.exists_min_image Finset.univ gap
    ⟨(i,i),Finset.mem_univ _⟩
  refine ⟨min (gap w) (1/200),lt_min (pos _) (by norm_num),?_⟩
  intro μ h
  obtain ⟨le,sm⟩ := le_min_iff.mp h.2
  refine ⟨⟨h.1,by linarith⟩,?_,?_⟩
  · intro j
    simpa [gap] using le.trans (mn (j,j) (Finset.mem_univ _))
  · intro j k jk pk
    simpa [gap,jk,pk] using le.trans (mn (j,k) (Finset.mem_univ _))

variable {μ : ℝ}

def corners (h : P.Margin μ) (shift : P.Vertex → ℝ) : Corners (P.side shift) μ where
  left := P.prev
  right := P.next
  distinct := P.distinct
  l i :=
    { x := i.val.1
      y := i.val.2
      different := (P.edge_prev i).diff.symm
      angle := by
        have hd := h.angle (P.prev i)
        rw [P.next_prev] at hd
        exact le_trans (show μ ≤ -((P.side shift i).det (P.side shift (P.prev i))) by
          change μ ≤ -((P.side 0 i).det (P.side 0 (P.prev i)))
          unfold Side.det at hd ⊢
          linarith) (neg_le_abs _)
      first := by rw [P.slack_formula,turn1,zero_div]
      second := by rw [P.slack_formula,P.next_prev,turn2,zero_div]
      margin := by
        intro k ik pk
        rw [P.slack_formula,← P.slack_formula 0]
        exact h.strict i k ik pk }
  r i :=
    { x := (P.next i).val.1
      y := (P.next i).val.2
      different := (P.edge_next i).diff
      angle := le_trans (h.angle i) (le_abs_self _)
      first := by rw [P.slack_formula,turn2,zero_div]
      second := by rw [P.slack_formula,turn1,zero_div]
      margin := by
        intro k ik nk
        rw [P.slack_formula,← P.slack_formula 0]
        exact h.strict _ _ nk (by rwa [P.prev_next]) }

theorem panel (h : P.Margin μ) (shift : P.Vertex → ℝ)
    (hs : ∀ i, |shift i| ≤ 3*μ^10/μ) : Panel (P.side shift) μ := by
  let C := P.corners h shift
  exact ⟨h.small,hs,fun i => ⟨C.left i,C.right i,C.distinct i,⟨C.l i⟩,⟨C.r i⟩⟩⟩

theorem edge_front (h : P.Margin μ) (shift : P.Vertex → ℝ) (i : P.Vertex) (u : ℝ) :
    (P.corners h shift).edge i u 0 =
      ((1-u)*i.val.1+u*(P.next i).val.1,(1-u)*i.val.2+u*(P.next i).val.2,0) := by
  simp [Corners.edge,Corner.X,Corner.Y,corners]

#print axioms SaddlePolygon.Boundary.Outline.tolerance
#print axioms SaddlePolygon.Boundary.Outline.front
#print axioms SaddlePolygon.Boundary.Outline.panel
#print axioms SaddlePolygon.Boundary.Outline.edge_front

end SaddlePolygon.Boundary.Outline
