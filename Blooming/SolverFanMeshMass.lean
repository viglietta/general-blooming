import SolverDeformGap
import SolverFanInteriorMeet

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped Classical
set_option maxHeartbeats 290000
variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
    {p : α → Point} {u v : α → ℝ} {s t : Set α} {x : Point}

theorem Gap.mass_unique (g : Gap K p d) (pos : 0 < d)
    (a : Allowed K u) (b : Allowed K v) (m : total u = total v)
    (e : place p u = place p v) : u = v := by
  have h := g.homogeneous (a.reduce b) (b.reduce a) reduced (total_rem m)
  rw [place_rem,e,sub_self,norm_zero] at h
  have bound : total (rem u v) ≤ 0 :=
    le_of_not_gt fun r => (mul_pos pos r).not_ge h
  have aux {w : α → ℝ} (z : Allowed K w) (c : total w ≤ 0) (i : α) : w i = 0 :=
    le_antisymm ((Finset.single_le_sum (f := w) (fun i _ => z.pos i)
      (Finset.mem_univ i)).trans c) (z.pos i)
  funext i
  have l := sub_eq_zero.mp (aux (a.reduce b) bound i)
  have r := sub_eq_zero.mp (aux (b.reduce a) (by rwa [← total_rem m]) i)
  exact l.trans ((min_comm _ _).trans r.symm)

theorem of_hull (a : s ∈ K) (h : x ∈ convexHull ℝ (p '' s)) :
    ∃ u, Allowed K u ∧ total u = 1 ∧ place p u = x ∧ ∀ i ∉ s, u i = 0 := by
  suffices w : convexHull ℝ (p '' s) ⊆ {q | ∃ u : α → ℝ, (∀ i, 0 ≤ u i) ∧
      total u = 1 ∧ place p u = q ∧ ∀ i ∉ s, u i = 0} by
    obtain ⟨u,f,t,e,z⟩ := w h
    exact ⟨u,⟨f,s,a,z⟩,t,e,z⟩
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i,hi,rfl⟩
    refine ⟨fun j => if i = j then 1 else 0,fun _ => by dsimp only; split <;> simp,?_,?_,?_⟩
    · simp [total]
    · simp [place,ite_smul]
    intro j hj
    simp [show i ≠ j by rintro rfl; contradiction]
  rintro _ ⟨u,f,t,rfl,z⟩ _ ⟨v,g,w,rfl,y⟩ l r h k m
  refine ⟨fun i => l*u i + r*v i,fun i => add_nonneg (mul_nonneg h (f i)) (mul_nonneg k (g i)),
    ?_,?_,fun i hi => by simp [z i hi,y i hi]⟩
  · simp only [total,Finset.sum_add_distrib,← Finset.mul_sum] at t w ⊢
    rw [t,w,mul_one,mul_one,m]
  simp only [place,add_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]

#print axioms Gap.mass_unique
#print axioms of_hull
end TriangleTree.Deform
