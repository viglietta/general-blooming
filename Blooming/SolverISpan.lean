import SolverQSpan
import SolverIDegree

namespace FiniteDrawing.FiniteZero
open RootBox

namespace Rep
variable {X Y : Type} [Fintype Y] {g : Y → X → ℝ} {H K : ℕ} {v w : X → ℝ}

theorem raise (u : Rep g H v) (h : H ≤ K) : Rep g K v := by
  obtain ⟨c,p,r⟩ := u
  exact ⟨c,fun i => (p i).trans h,r⟩

theorem add (u : Rep g H v) (t : Rep g K w) : Rep g (H+K) (fun x => v x + w x) := by
  obtain ⟨c,p,r⟩ := u
  obtain ⟨d,q,s⟩ := t
  refine ⟨fun i => c i + d i,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (p i) (q i)),?_⟩
  intro x
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,r,s]

theorem scale (u : Rep g H v) (a : ℤ) : Rep g (a.natAbs*H) (fun x => v x * (a : ℝ)) := by
  obtain ⟨c,p,r⟩ := u
  refine ⟨fun i => a * c i,fun i => ?_,fun x => ?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (p i)
  · simp only [r,Int.cast_mul]
    rw [mul_comm,Finset.mul_sum]
    simp only [mul_assoc]

theorem column (g : Y → X → ℝ) (i : Y) : Rep g 1 (g i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,fun x => ?_⟩
  · by_cases e : j = i <;> simp [e]
  · simp

end Rep

variable {ι : Type} [Fintype ι]

theorem IDegree.weighted {X Y : Type} [Fintype Y]
    (x : X → ι → ℝ) (g : Y → X → ℝ) {d H K : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : IDegree d H f) (z : X → ℝ)
    (h : ∀ p, total p ≤ d → Rep g K (fun a => z a * mono x p a)) :
    Rep g (H*K) (fun a => z a * f (x a)) := by
  classical
  induction hf generalizing z K with
  | const c =>
    have u := h 0 (by simp [total])
    have hz : Rep g K z := by simpa [mono] using u
    exact hz.scale c
  | coord i =>
    have u := h (unitPower i 1) (by rw [total_unit])
    simpa only [mono_unit,pow_one,one_mul] using u
  | add _ _ hi hj =>
    simp only [mul_add,add_mul]
    exact (hi z h).add (hj z h)
  | @mul n m H L v w _ _ hi hj =>
    rw [Nat.mul_comm H L,Nat.mul_assoc]
    rw [show (fun a => z a * (v (x a) * w (x a))) =
      (fun a => (z a * v (x a)) * w (x a)) from funext fun a => (mul_assoc ..).symm]
    apply hj (fun a => z a * v (x a))
    intro p hp
    have u := hi (K:=K) (fun a => z a * mono x p a) (by
      intro q hq
      have v := h (p+q) (by rw [total_add]; omega)
      simpa only [mono_add,mul_assoc] using v)
    simpa only [mul_right_comm] using u
  | raise _ e b hi =>
    exact (hi z (fun p hp => h p (hp.trans e))).raise (Nat.mul_le_mul_right _ b)

variable {D H B : ℕ} {f : ι → (ι → ℝ) → ℝ}
open scoped Classical

theorem feature_rep (hf : ∀ i, IDegree D H (f i)) (hH : 1 ≤ H) (a : ℕ) (p : ι → ℕ)
    (h : a + ∑ i, p i ≤ B) :
    Rep (fun u : Fin (B+1) × (ι → Fin (D+1)) =>
      feature D f u.1.val (fun i => (u.2 i).val)) (H^B) (feature D f a p) := by
  let col := fun u : Fin (B+1) × (ι → Fin (D+1)) =>
    feature D f u.1.val (fun i => (u.2 i).val)
  suffices ∀ m b r, total r = m → b + m ≤ B → Rep col (H^m) (feature D f b r) from
    (this _ a p rfl h).raise (Nat.pow_le_pow_right hH ((Nat.le_add_left _ _).trans h))
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b r hr hb
    by_cases small : ∀ i, r i < D+1
    · exact (Rep.column col (⟨b,by omega⟩,fun i => ⟨r i,small i⟩)).raise
        (Nat.one_le_pow _ _ hH)
    obtain ⟨i,hi⟩ := not_forall.mp small
    let q := r - unitPower i (D+1)
    have pr : r = q + unitPower i (D+1) := by
      funext j
      change r j = r j - unitPower i (D+1) j + unitPower i (D+1) j
      symm
      apply Nat.sub_add_cancel
      by_cases e : j = i
      · subst j
        simpa [unitPower] using Nat.le_of_not_gt hi
      · simp [unitPower,e]
    rw [pr,total_add,total_unit] at hr
    have hm : m = total q + D + 1 := by omega
    rw [pr,feature_step,hm,pow_succ']
    apply IDegree.weighted (fun v : Points D f => v.val.2) col (hf i)
    intro t ht
    rw [← feature_add]
    have u := ih (total (q+t)) (by rw [total_add]; omega) (b+1) (q+t) rfl
      (by rw [total_add]; omega)
    exact u.raise (Nat.pow_le_pow_right hH (by rw [total_add]; omega))

#print axioms IDegree.weighted
#print axioms feature_rep
end FiniteDrawing.FiniteZero
