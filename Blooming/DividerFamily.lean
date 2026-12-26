import DividerSpace
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

def levels (r D : ℝ) (m : ℕ) := r^45*(1000*D)^m

structure Scale (I : SingleCut.Instance n) (r D : ℝ) : Prop where
  left : Space r (Fintype.card (Row I))
  right : Space r (Fintype.card (Col I))
  large : 1 ≤ D
  small : ∀ m ≤ 2*groups I, 200000*D*levels r D m ≤ r^44

theorem choose_scale (I : SingleCut.Instance n) {D ε : ℝ} (large : 1 ≤ D) (pos : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧ Scale I r D := by
  let nL := Fintype.card (Row I)
  let nR := Fintype.card (Col I)
  let N := max nL nR
  let K := (1000*D)^(2*groups I)
  have d : 0 < D := lt_of_lt_of_le zero_lt_one large
  have k : 0 < K := by unfold K; positivity
  obtain ⟨r,pr,e,S⟩ := space_exists N (lt_min pos (by positivity : 0 < 1/(200000*D*K)))
  have down {n : ℕ} (h : n ≤ N) : Space r n :=
    ⟨S.toSmall,(Nat.cast_le.mpr h).trans S.room,S.tight.trans_le (DividerSpine.pitch_anti h)⟩
  obtain ⟨ep,ek⟩ := lt_min_iff.mp e
  refine ⟨r,pr,ep,down (le_max_left nL nR),down (le_max_right nL nR),large,?_⟩
  intro m hm
  have u : (1000*D)^m ≤ K := pow_le_pow_right₀ (by linarith) hm
  have sm := (lt_div_iff₀ (by positivity : (0:ℝ) < 200000*D*K)).mp ek
  calc
    _ ≤ 200000*D*(r^45*K) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity)
    _ = r^44 * (r*(200000*D*K)) := by ring
    _ ≤ r^44 := mul_le_of_le_one_right (by positivity) sm.le

theorem Scale.tiny {D : ℝ} (S : Scale I r D) {m : ℕ} (hm : m ≤ 2*groups I) :
    0 < levels r D m ∧ levels r D m ≤ r^44 := by
  have d := S.large
  have positive : 0 < D := by linarith only [d]
  have pr := S.left.pos
  have lt : 0 < levels r D m := by unfold levels; positivity
  exact ⟨lt,(le_mul_of_one_le_left lt.le (by linarith only [d] : 1 ≤ 200000*D)).trans
    (S.small _ hm)⟩

namespace Scheme
variable (Z : Scheme I)

def level (l : Row I) (k : Col I) := min (DividerTree.phase (Z.D.mount (.inl l)))
  (DividerTree.phase (Z.D.mount (.inr k)))

theorem level_le (l : Row I) (k : Col I) : Z.level l k ≤ 2*groups I := by
  apply (min_le_left _ _).trans
  rcases Z.D.left_chain l with eq|⟨i,eq⟩
  · rw [eq]; exact Nat.zero_le _
  rw [eq]
  simp [DividerTree.phase]

theorem in_level (i : Fin (groups I)) (c : Bool) :
    Z.level (Z.P.left (i,c)) (Z.P.right (i.castSucc,c)) = 2*i.val := by
  rw [level,Z.D.left_phase,Z.D.right_phase,Fin.val_castSucc]
  omega

theorem out_level (i : Fin (groups I)) (c : Bool) :
    Z.level (Z.P.left (i,c)) (Z.P.right (i.succ,c)) = 2*i.val+1 := by
  rw [level,Z.D.left_phase,Z.D.right_phase,Fin.val_succ]
  omega

variable {D : ℝ}

def board (Z : Scheme I) (S : Scale I r D) : Board Z r where
  small := S.left.toSmall
  row l := S.left.rail (s:=1) (by norm_num) (Z.rowNum l)
    (place_pos _ _) (place_le _ _)
  col k := S.right.rail (s:=-1) (by norm_num) (Z.colNum k)
    (place_pos _ _) (place_le _ _)
  positive l := by
    change (1:ℝ) ≤ (place Z.rowKey l:ℝ)
    exact_mod_cast place_pos Z.rowKey l
  positive' k := by
    change (1:ℝ) ≤ (place Z.colKey k:ℝ)
    exact_mod_cast place_pos Z.colKey k
  left _ := rfl
  right _ := rfl
  separate := place_sep Z.row_inj
  separate' := place_sep Z.col_inj
  wall l k := levels r D (Z.level l k)
  smallWall l k _ := S.tiny (Z.level_le l k)

end Scheme

theorem family (I : SingleCut.Instance n) {D ε : ℝ} (large : 1 ≤ D) (pos : 0 < ε) :
    ∃ (Z : Scheme I) (r : ℝ) (S : Scale I r D), 0 < r ∧ r < ε ∧
      let B := Z.board S
      B.layout.IsTree ∧ (∀ f, DividerTree.sides Z.D.mount B.sides f ≤ 12) ∧
      Nat.card {e : B.layout.Face × B.layout.Face // B.layout.Keeps e.1 e.2} + 1 =
        Nat.card B.layout.Face ∧ Nat.card B.layout.Face ≤ 600 * size I + 1700 := by
  obtain ⟨Z⟩ := scheme I
  obtain ⟨t,a,b,S⟩ := choose_scale I large pos
  exact ⟨Z,t,S,a,b,(Z.board S).tree⟩

#print axioms choose_scale
#print axioms family
end FreeNet.Distributed.Twelve
