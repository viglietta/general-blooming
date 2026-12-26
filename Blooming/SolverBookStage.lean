import SolverBookScene
import DividerRelease
import DividerPoseSafeChart

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open SaddleMount.GuardChord SaddlePolygon
open FreeNet.Distributed.Twelve.Front (dial five clock)

def finish : Blade I → ℝ := Sum.elim (stopL S) (stopR T)

theorem five_lt (b : Blade I) : five r < finish S T b := by
  rcases b with i|j
  · exact (Attach.bar_sound (Attach.rows I) S .left (orderL I i).isLt 1 le_rfl (by norm_num)).five_lt
  exact (Attach.bar_sound (Attach.cols I) T .right (orderR I j).isLt 1 le_rfl (by norm_num)).five_lt

structure Release (q : Blade I → ℝ) : Prop where
  span : ∀ b, five r ≤ q b ∧ q b ≤ finish S T b
  left : ∀ i j, (orderL I j).val < (orderL I i).val →
    q (.inl j) = five r ∨ q (.inl i) = stopL S i
  right : ∀ i j, (orderR I j).val < (orderR I i).val →
    q (.inr j) = five r ∨ q (.inr i) = stopR T i
  cross : (∀ k, q (.inr k) = five r) ∨ (∀ l, q (.inl l) = stopL S l)

def Stage (q : Blade I → ℝ) :=
  (∃ p ∈ clear (padded I) (selector I) (Twelve.marked I), q = dial r p) ∨ Release S T q

def tick (I : SingleCut.Instance n) : Blade I → ℕ := Sum.elim
  (fun i => Fintype.card (A I) - ((orderL I i).val+1))
  (fun j => Fintype.card (A I) + (Fintype.card (B I) - ((orderR I j).val+1)))

def ramp (t : ℝ) (b : Blade I) := max 0 (min 1 (clock I t - ↑(tick I b)))

def opening (t : ℝ) (b : Blade I) := mix (five r) (finish S T b) (ramp t b)

private theorem pending (t : ℝ) (b : Blade I) (h : clock I t ≤ ↑(tick I b)) :
    opening S T t b = five r := by
  have e : ramp t b = 0 := max_eq_left (min_le_of_right_le (by linarith))
  simp [opening,e,mix]

private theorem done (t : ℝ) (b : Blade I) (h : ↑(tick I b)+1 ≤ clock I t) :
    opening S T t b = finish S T b := by
  have e : ramp t b = 1 := by
    unfold ramp
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [opening,e,mix]

private theorem sequence (t : ℝ) (i j : Blade I) (h : tick I i < tick I j) :
    opening S T t j = five r ∨ opening S T t i = finish S T i := by
  have e : (tick I i:ℝ)+1 ≤ (tick I j:ℝ) := by exact_mod_cast h
  rcases le_total (clock I t) ↑(tick I j) with u|u
  · exact .inl (pending S T t j u)
  exact .inr (done S T t i (e.trans u))

theorem legal_opening (t : ℝ) : Release S T (opening S T t) := by
  constructor
  · intro b
    have q := five_lt S T b
    have v : ramp t b ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have h := between v (five r) (finish S T b)
    exact h.resolve_right (fun e => q.not_ge (e.1.trans e.2))
  · intro i j h
    apply sequence S T t
    simp only [tick,Sum.elim_inl]
    have u := (orderL I i).isLt
    omega
  · intro i j h
    apply sequence S T t
    simp only [tick,Sum.elim_inr]
    have u := (orderR I i).isLt
    omega
  · by_cases h : clock I t ≤ ↑(Fintype.card (A I))
    · left
      intro k
      apply pending
      apply h.trans
      exact Nat.cast_le.mpr (Nat.le_add_right _ _)
    right
    intro l
    apply done
    refine le_trans ?_ (le_of_not_ge h)
    have u := (orderL I l).isLt
    exact_mod_cast (by simp only [tick,Sum.elim_inl]; omega :
      tick I (.inl l)+1 ≤ Fintype.card (A I))

theorem release_path : JoinedIn {q | Release S T q} (fun _ => five r) (finish S T) := by
  have c : Continuous (opening S T) := by
    unfold opening mix ramp clock
    fun_prop
  refine JoinedIn.ofLine c.continuousOn ?_ ?_ ?_
  · funext b
    apply pending
    simp [clock]
  · funext b
    apply done
    have u : tick I b ≤ Fintype.card (A I)+Fintype.card (B I) := by
      rcases b with i|j <;> simp only [tick,Sum.elim_inl,Sum.elim_inr] <;> omega
    change _ ≤ ((Fintype.card (A I):ℝ)+(Fintype.card (B I):ℝ)+1)*1
    rw [mul_one]
    exact_mod_cast Nat.add_le_add_right u 1
  · rintro _ ⟨t,_,rfl⟩
    exact legal_opening S T t

#print axioms release_path
end TriangleTree.Book.Clear
