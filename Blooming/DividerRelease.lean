import DividerPoseSafeStage
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Front
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)
def tick : Blade I → ℕ := Sum.elim
  (fun l => Fintype.card (Row I) - Z.rowNum l)
  (fun k => Fintype.card (Row I) + (Fintype.card (Col I) - Z.colNum k))

def clock (I : SingleCut.Instance n) (t : ℝ) :=
  ((Fintype.card (Row I):ℝ)+(Fintype.card (Col I):ℝ)+1)*t

def rampAt (t : ℝ) (b : Blade I) := max 0 (min 1 (clock I t - ↑(tick Z b)))
def opening (t : ℝ) (b : Blade I) := mix (five r) (finish Z S b) (rampAt Z t b)

theorem pending (t : ℝ) (b : Blade I) (h : clock I t ≤ ↑(tick Z b)) :
    opening Z S t b = five r := by
  have e : rampAt Z t b = 0 := max_eq_left (min_le_of_right_le (by linarith))
  simp [opening,e,mix]

theorem done (t : ℝ) (b : Blade I) (h : ↑(tick Z b)+1 ≤ clock I t) :
    opening Z S t b = finish Z S b := by
  have e : rampAt Z t b = 1 := by
    unfold rampAt
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [opening,e,mix]

theorem sequence (t : ℝ) (i j : Blade I) (h : tick Z i < tick Z j) :
    opening Z S t j = five r ∨ opening Z S t i = finish Z S i := by
  have e : (tick Z i:ℝ)+1 ≤ (tick Z j:ℝ) := by exact_mod_cast h
  rcases le_total (clock I t) ↑(tick Z j) with u|u
  · exact .inl (pending Z S t j u)
  exact .inr (done Z S t i (e.trans u))

theorem legal_opening (t : ℝ) : Release Z S (opening Z S t) := by
  constructor
  · intro b
    have q := five_lt Z S b
    have v : rampAt Z t b ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have h := between v (five r) (finish Z S b)
    exact h.resolve_right (fun e => q.not_ge (e.1.trans e.2))
  · intro i j h
    apply sequence Z S t
    change Fintype.card (Row I)-Z.rowNum i < Fintype.card (Row I)-Z.rowNum j
    have z : Z.rowNum i ≤ Fintype.card (Row I) := place_le _ _
    omega
  · intro i j h
    apply sequence Z S t
    simp only [tick,Sum.elim_inr,Nat.add_lt_add_iff_left]
    have z : Z.colNum i ≤ Fintype.card (Col I) := place_le _ _
    omega
  · by_cases h : clock I t ≤ ↑(Fintype.card (Row I))
    · left
      intro k
      apply pending
      apply h.trans
      exact Nat.cast_le.mpr (Nat.le_add_right _ _)
    right
    intro l
    apply done
    refine le_trans ?_ (le_of_not_ge h)
    have p : 1 ≤ Z.rowNum l := place_pos _ _
    have u : Z.rowNum l ≤ Fintype.card (Row I) := place_le _ _
    exact_mod_cast (by change Fintype.card (Row I)-Z.rowNum l+1 ≤ _; omega :
      tick Z (.inl l)+1 ≤ Fintype.card (Row I))

theorem release_path : JoinedIn {q | Release Z S q} (fun _ => five r) (finish Z S) := by
  have c : Continuous (opening Z S) := by
    unfold opening mix rampAt clock
    fun_prop
  refine JoinedIn.ofLine c.continuousOn ?_ ?_ ?_
  · funext b
    apply pending
    simp [clock]
  · funext b
    apply done
    have u : tick Z b ≤ Fintype.card (Row I)+Fintype.card (Col I) := by
      rcases b with l|k <;> simp only [tick,Sum.elim_inl,Sum.elim_inr] <;> omega
    simp only [clock,mul_one]
    exact_mod_cast Nat.add_le_add_right u 1
  · rintro _ ⟨t,_,rfl⟩
    exact legal_opening Z S t

#print axioms release_path
end Front
end FreeNet.Distributed.Twelve
