import SolverDeformGap

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

def Slow (K : Set (Set α)) (p q : α → Point) (L : ℝ) :=
  ∀ u v, Allowed K u → Allowed K v → total u = 1 → total v = 1 →
    dist (place (q-p) u) (place (q-p) v) ≤ L * dist (place p u) (place p v)

theorem Gap.slow {L : ℝ} (g : Gap K p d) (a : 0 ≤ L)
    (small : ∀ i, dist (q i) (p i) ≤ L*d/2) : Slow K p q L := by
  have l : ∀ i, ‖(q-p) i‖ ≤ L*d/2 := by
    simpa only [Pi.sub_apply,← dist_eq_norm] using small
  intro u v h k f b
  have e := total_rem (f.trans b.symm)
  have t := g.homogeneous (h.reduce k) (k.reduce h) reduced e
  rw [dist_eq_norm,dist_eq_norm,← place_rem (q-p),← place_rem p]
  refine (norm_sub_le _ _).trans ?_
  have x := place_limit (h.reduce k) l
  have y := place_limit (k.reduce h) l
  rw [← e] at y
  linarith only [x,y,mul_le_mul_of_nonneg_left t a]

variable {β : Type} [Fintype β] {J : Set (Set β)}

def merge (f : α → β) (u : α → ℝ) (j : β) := ∑ i, if f i = j then u i else 0

theorem total_merge (f : α → β) (u : α → ℝ) : total (merge f u) = total u := by
  unfold total merge
  rw [Finset.sum_comm]
  simp

theorem place_merge (f : α → β) (u : α → ℝ) (p : β → Point) :
    place p (merge f u) = place (p ∘ f) u := by
  simp only [place,merge,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp

def Covered (K : Set (Set α)) (J : Set (Set β)) (f : α → β) :=
  ∀ s ∈ K, ∃ t ∈ J, ∀ i ∈ s, f i ∈ t

omit [Fintype β] in
theorem Allowed.merge_ok {f : α → β} (a : Covered K J f) (h : Allowed K u) :
    Allowed J (merge f u) := by
  obtain ⟨s,hs,b⟩ := h.localize
  obtain ⟨t,ht,c⟩ := a s hs
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => by split <;> first | exact h.pos i | exact le_rfl)
  refine ⟨t,ht,fun j hj => Finset.sum_eq_zero ?_⟩
  intro i _
  split
  · rename_i e
    exact b i (fun hi => hj (e ▸ c i hi))
  exact rfl

theorem Slow.cut {f : α → β} {P Q : β → Point} {L : ℝ} (a : Covered K J f)
    (h : Slow J P Q L) : Slow K (P ∘ f) (Q ∘ f) L := by
  intro u v x y m n
  have l := h _ _ (x.merge_ok a) (y.merge_ok a)
    ((total_merge f u).trans m) ((total_merge f v).trans n)
  rw [place_merge,place_merge,place_merge,place_merge] at l
  exact l

#print axioms Gap.slow
#print axioms Slow.cut
end TriangleTree.Deform
