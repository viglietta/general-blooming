import SolverSampleShellSpeed

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {σ : ℝ}

theorem first_projection (m : RimAt L i P) (n : RimAt L j Q) (t τ σ : ℝ) :
    P.2.2*((L i).shift+gain (L i).shift t τ) -
      Q.2.2*((L i).shift+cosine (L i) (L j)*gain (L j).shift t σ) ≤
        2*dist (pose (L i) t τ P) (pose (L j) t σ Q) := by
  have w := line_le (L i) (pose (L i) t τ P) (pose (L j) t σ Q)
  rw [m.gain_line,line_push] at w
  linarith only [w,other n.1 i]

theorem same_estimate (m : RimAt L i P) (n : RimAt L j Q)
    (a : 0 < (L i).shift) (h : 0 < (L j).shift)
    (l : cosine (L i) (L j) < 1) (w : 0 < t) (v : τ ∈ Set.Ico (0:ℝ) 1)
    (g : σ = τ ∨ σ = 1 ∧ (L i).shift ≤ (L j).shift) :
    pairRate (L i).shift (L j).shift (cosine (L i) (L j)) t * P.2.2 * (1-τ) ≤
      dist (pose (L i) t τ P) (pose (L j) t σ Q) := by
  have v' : τ ∈ Set.Icc (0:ℝ) 1 := ⟨v.1,v.2.le⟩
  have s : σ ∈ Set.Icc (0:ℝ) 1 := by
    rcases g with rfl|⟨rfl,_⟩
    · exact v'
    exact ⟨zero_le_one,le_rfl⟩
  have e := first_projection n m t σ τ
  rw [cosine_comm,dist_comm] at e

  refine linear_rate a h l w v' (gain_nonneg h t s) (gain_le h w s)
    ?_ m.1.1.1 n.1.1.1 dist_nonneg (first_projection m n t τ σ) e
  rcases g with rfl|⟨rfl,ah⟩
  · exact (both_open a h w v).2.2
  rw [gain_closed h]
  exact (bridge_fixed a ah w v).2.2

def singleRate (b : Bool) (I H : Side) (t : ℝ) :=
  pairRate (wall b I).shift (wall b H).shift (cosine I H) t

theorem single_pos (F : Panel L μ) (g : i ≠ j)
    (a : 0 < (wall b (L i)).shift) (h : 0 < (wall b (L j)).shift) (w : 0 < t) :
    0 < singleRate b (L i) (L j) t :=
  pairRate_pos a h (F.distinct_normals g) w

theorem moving (F : Panel L μ) (g : i ≠ j)
    (m : RimAt L i P) (n : RimAt L j Q)
    (a : 0 < (wall b (L i)).shift) (h : 0 < (wall b (L j)).shift)
    (w : 0 < t) (v : τ ∈ Set.Ico (0:ℝ) 1) :
    singleRate b (L i) (L j) t * (cross b 1 P).2.2 * (1-τ) ≤
      dist (swing b (L i) t τ P) (swing b (L j) t τ Q) := by
  rw [swing,swing,dist_cross]
  exact same_estimate (L:=orient b L) (i:=i) (j:=j) (m.exchange b) (n.exchange b) a h (F.distinct_normals g) w v (.inl rfl)

theorem bridge (F : Panel L μ) (g : i ≠ j)
    (m : RimAt L i P) (n : RimAt L j Q) (a : 0 < (L i).shift)
    (h : (L i).shift ≤ (L j).shift) (w : 0 < t) (v : τ ∈ Set.Ico (0:ℝ) 1) :
    singleRate false (L i) (L j) t * P.2.2 * (1-τ) ≤
      dist (swing false (L i) t τ P) (placed t Q) := by
  have l := same_estimate m n a (a.trans_le h) (F.distinct_normals g) w v (.inr ⟨rfl,h⟩)
  rw [pose_start (a.trans_le h)] at l
  exact l

#print axioms single_pos
#print axioms moving
#print axioms bridge
end TriangleTree.Book.Jacket
