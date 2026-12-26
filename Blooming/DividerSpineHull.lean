import PolygonBoundaryOutput

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 700000

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  nonzero : a ≠ 0 ∨ b ≠ 0

namespace Form
variable (F : Form)

def val (x : Point) := F.a*x.1 + F.b*x.2 + F.c

theorem cont : Continuous F.val := by unfold val; fun_prop

theorem collinear {x y z : Point} (fx : F.val x = 0) (fy : F.val y = 0)
    (fz : F.val z = 0) : turn x y z = 0 := by
  unfold val at fx fy fz
  unfold turn
  rcases F.nonzero with h|h
  · apply mul_left_cancel₀ h
    linear_combination (z.2-x.2)*fy - (y.2-x.2)*fz + (y.2-z.2)*fx
  · apply mul_left_cancel₀ h
    linear_combination (y.1-x.1)*fz - (z.1-x.1)*fy + (z.1-y.1)*fx

theorem along {s t : ℝ} (h : s+t=1) (x y : Point) :
    F.val (s • x + t • y) = s*F.val x + t*F.val y := by
  simp only [val,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [congrArg (· * F.c) h]

theorem endpoints {K : Set Point} (co : IsCompact K)
    (ne : (K ∩ {x | F.val x = 0}).Nonempty) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K, F.val x = 0 →
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ x = s • a + t • b := by
  have c := co.inter_right (isClosed_eq F.cont (continuous_const (y:=0)))
  rcases F.nonzero with h|h
  · obtain ⟨a,ha,lo⟩ := c.exists_isMinOn ne continuous_snd.continuousOn
    obtain ⟨b,hb,hi⟩ := c.exists_isMaxOn ne continuous_snd.continuousOn
    refine ⟨a,ha.1,b,hb.1,?_⟩
    intro x hx e
    obtain ⟨s,t,hs,ht,st,eq⟩ := weighted (lo ⟨hx,e⟩) (hi ⟨hx,e⟩)
    have u : F.val (s • a + t • b) = 0 := by rw [F.along st,ha.2,hb.2]; ring
    have v : x.2 = (s • a + t • b).2 := eq.symm
    refine ⟨s,t,hs,ht,st,Prod.ext ?_ v⟩
    apply mul_left_cancel₀ h
    unfold val at e u
    rw [v] at e
    linarith only [e,u]
  · obtain ⟨a,ha,lo⟩ := c.exists_isMinOn ne continuous_fst.continuousOn
    obtain ⟨b,hb,hi⟩ := c.exists_isMaxOn ne continuous_fst.continuousOn
    refine ⟨a,ha.1,b,hb.1,?_⟩
    intro x hx e
    obtain ⟨s,t,hs,ht,st,eq⟩ := weighted (lo ⟨hx,e⟩) (hi ⟨hx,e⟩)
    have u : F.val (s • a + t • b) = 0 := by rw [F.along st,ha.2,hb.2]; ring
    have v : x.1 = (s • a + t • b).1 := eq.symm
    refine ⟨s,t,hs,ht,st,Prod.ext v ?_⟩
    apply mul_left_cancel₀ h
    unfold val at e u
    rw [v] at e
    linarith only [e,u]

end Form

variable {K : Set Point}

theorem boundary_hull (co : IsCompact K) {M : Set Point} (cv : Convex ℝ M)
    (sub : ∀ x ∈ K, x ∉ interior K → x ∈ M) : K ⊆ M := by
  intro z hz
  let S := K ∩ {x : Point | x.1 = z.1}
  have c : IsCompact S := co.inter_right (isClosed_eq continuous_fst continuous_const)
  have ne : S.Nonempty := ⟨z,hz,rfl⟩
  obtain ⟨a,ha,lo⟩ := c.exists_isMinOn ne continuous_snd.continuousOn
  obtain ⟨b,hb,hi⟩ := c.exists_isMaxOn ne continuous_snd.continuousOn
  have x : a ∈ M := by
    apply sub _ ha.1
    intro h
    obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have l : (a.1,a.2-ε/2) ∈ K := by
      apply ball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,sub_right_comm,
        sub_self,zero_sub,abs_neg,abs_of_pos (half_pos he)]
      exact ⟨he,half_lt_self he⟩
    have t : a.2 ≤ a.2-ε/2 := lo ⟨l,ha.2⟩
    linarith
  have y : b ∈ M := by
    apply sub _ hb.1
    intro h
    obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have l : (b.1,b.2+ε/2) ∈ K := by
      apply ball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
        add_sub_cancel_left,abs_of_pos (half_pos he)]
      exact ⟨he,half_lt_self he⟩
    have t : b.2+ε/2 ≤ b.2 := hi ⟨l,hb.2⟩
    linarith
  obtain ⟨s,t,hs,ht,st,eq⟩ := weighted (lo (show z ∈ S from ⟨hz,rfl⟩)) (hi ⟨hz,rfl⟩)
  have e : z = s • a + t • b := by
    refine Prod.ext ?_ eq.symm
    change z.1 = s*a.1+t*b.1
    rw [show a.1 = z.1 from ha.2,show b.1 = z.1 from hb.2,← add_mul,st,one_mul]
  rw [e]
  exact cv x y hs ht st

theorem edge_boundary (P : Outline K) (i : P.Vertex) (z : Point)
    (e : turn i.val (P.next i).val z = 0) : z ∉ interior K := by
  intro h
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have h₁ : (z.1+ε/2,z.2) ∈ K := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
      add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact ⟨half_lt_self he,he⟩
  have h₂ : (z.1,z.2+ε/2) ∈ K := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
      add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact ⟨he,half_lt_self he⟩
  have h₃ : (z.1-ε/2,z.2) ∈ K := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,sub_right_comm,
      sub_self,zero_sub,abs_neg,abs_of_pos (half_pos he)]
    exact ⟨half_lt_self he,he⟩
  have h₄ : (z.1,z.2-ε/2) ∈ K := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,sub_right_comm,
      sub_self,zero_sub,abs_neg,abs_of_pos (half_pos he)]
    exact ⟨he,half_lt_self he⟩
  have u := P.support h₁ i
  have v := P.support h₂ i
  have w := P.support h₃ i
  have t := P.support h₄ i
  apply (P.edge_next i).diff
  simp only [turn] at e u v w t
  apply Subtype.ext
  apply Prod.ext <;> apply mul_left_cancel₀ he.ne' <;> linarith only [e,u,v,w,t]

variable {J : Type} [Fintype J] (F : J → Form)

theorem outline (co : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hit : ∀ x ∈ K, x ∉ interior K → ∃ i, (F i).val x = 0) :
    Nonempty (Outline K) := by
  let U := {i : J // (K ∩ {x | (F i).val x = 0}).Nonempty}
  choose a ha b hb e using fun i : U => (F i.val).endpoints co i.property
  let G := Finset.univ.image a ∪ Finset.univ.image b
  have eq : convexHull ℝ (G : Set Point) = K := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ cv
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact ha i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hb i
    · apply boundary_hull co (convex_convexHull _ _)
      intro x hx he
      obtain ⟨j,hj⟩ := hit x hx he
      let i : U := ⟨j,x,hx,hj⟩
      obtain ⟨s,t,hs,ht,st,eq⟩ := e i x hx hj
      have a' : a i ∈ (G : Set Point) := Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have b' : b i ∈ (G : Set Point) := Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [eq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ a') (subset_convexHull ℝ _ b') hs ht st
  obtain ⟨P,_⟩ := extract eq full
  exact ⟨P⟩

theorem outline_bound (P : Outline K) (cv : Convex ℝ K)
    (hit : ∀ x ∈ K, x ∉ interior K → ∃ i, (F i).val x = 0)
    (oneSide : ∀ i, (∀ x ∈ K, 0 ≤ (F i).val x) ∨ (∀ x ∈ K, (F i).val x ≤ 0)) :
    P.verts.card ≤ Fintype.card J := by
  have both (i : P.Vertex) : ∃ j, (F j).val i.val = 0 ∧ (F j).val (P.next i).val = 0 := by
    let z := (1/2:ℝ) • i.val + (1/2:ℝ) • (P.next i).val
    have a := P.mem i
    have b := P.mem (P.next i)
    have st : (1/2:ℝ)+1/2=1 := by norm_num
    have h : z ∈ K := cv a b (by norm_num) (by norm_num) st
    have e : turn i.val (P.next i).val z = 0 := by
      unfold z; rw [turn_mix st,turn1,turn2]; ring
    obtain ⟨j,hj⟩ := hit z h (edge_boundary P i z e)
    unfold z at hj
    rw [Form.along _ st] at hj
    refine ⟨j,?_⟩
    rcases oneSide j with f|f <;> constructor <;> linarith only [hj,f _ a,f _ b]
  choose g hg using both
  have inj : Function.Injective g := by
    intro i k e
    have a := hg i
    rw [e] at a
    have b := hg k
    by_contra ne
    have u : P.next i = k := by
      by_contra no
      exact ((P.edge_next i).support k ne no).ne' ((F _).collinear a.1 a.2 b.1)
    have v : P.next k = i := by
      by_contra no
      exact ((P.edge_next k).support i (Ne.symm ne) no).ne' ((F _).collinear b.1 b.2 a.1)
    exact P.distinct k (by rw [v,← u,P.prev_next])
  simpa only [Outline.Vertex,Fintype.card_coe] using Fintype.card_le_of_injective g inj

#print axioms outline
#print axioms outline_bound
end FreeNet.Distributed.DividerSpine
