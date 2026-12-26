import ShellReferenceLeaf

namespace SaddleShell
noncomputable section
open Set
namespace LeafRef

variable {n : ℕ} {j k : Fin (n+1)} {u v q : ℝ}

def run (j : Fin (n+1)) (u : ℝ) := (j.val:ℝ)+u

def Cyclic (j k : Fin (n+1)) (u v : ℝ) : Prop :=
  (j = k ∧ u = v) ∨ (k = j+1 ∧ u = 1 ∧ v = 0) ∨ (j = k+1 ∧ u = 0 ∧ v = 1)

theorem cyclic_symm : Cyclic j k u v ↔ Cyclic k j v u := by
  unfold Cyclic
  constructor <;> rintro (⟨rfl,rfl⟩|⟨hh,rfl,rfl⟩|⟨hh,rfl,rfl⟩)
  all_goals first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨hh,rfl,rfl⟩) |
    exact .inr (.inr ⟨hh,rfl,rfl⟩)

theorem lower (hj : j ≠ 0) : (1:ℝ) ≤ j.val := by
  have hu : j.val ≠ 0 := fun h => hj (Fin.ext h)
  exact_mod_cast (show 1 ≤ j.val by omega)

theorem upper (j : Fin (n+1)) : (j.val:ℝ) ≤ n := by
  exact_mod_cast (show j.val ≤ n by omega)

theorem run_range (hj : j ≠ 0) (hu : u ∈ UnitRange) :
    run j u ∈ Icc (1:ℝ) (n+1) :=
  ⟨le_add_of_le_of_nonneg (lower hj) hu.1,add_le_add (upper j) hu.2⟩

theorem run_surj (hn : 1 ≤ n) (hq : q ∈ Icc (1:ℝ) (n+1)) :
    ∃ j : Fin (n+1), j ≠ 0 ∧ ∃ u ∈ UnitRange, run j u = q := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hs : (n:ℝ)+1 ≤ q
    · refine ⟨Fin.last (n+1),by simp, q-((n:ℝ)+1),?_,?_⟩
      · exact ⟨sub_nonneg.mpr hs,by linarith [hq.2,Nat.cast_add_one (R := ℝ) n]⟩
      · simp [run]
    · have h : 1 ≤ n := by
        by_contra! he
        have : n = 0 := by omega
        simp [this] at hs
        exact hs.not_ge hq.1
      obtain ⟨j,hj,u,hu,he⟩ := ih h ⟨hq.1,le_of_not_ge hs⟩
      exact ⟨⟨j.val,by omega⟩,by
        intro hh
        have eq := congrArg Fin.val hh
        exact hj (Fin.ext eq),u,hu,he⟩

theorem surround (hj : j ≠ 0) (hu : u ∈ UnitRange) :
    (run j u = 1 ↔ j = 0+1 ∧ u = 0) ∧
    (run j u = (n:ℝ)+1 ↔ 0 = j+1 ∧ u = 1) := by
  have hn : 0 < n := by omega
  have ha : (↑((0:Fin (n+1))+1) : ℕ) = 1 := by
    rw [Fin.val_add_one]
    simp [hn.ne']
  unfold run
  constructor
  · constructor
    · intro he
      have h : (j.val:ℝ) = 1 := by linarith [lower hj,hu.1]
      exact ⟨Fin.ext (by rw [ha]; exact_mod_cast h),by linarith⟩
    · rintro ⟨rfl,rfl⟩
      rw [ha]; norm_num
  · constructor
    · intro he
      have h : (j.val:ℝ) = n := by linarith [upper j,hu.2]
      have hh : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; exact_mod_cast h)
      exact ⟨by rw [hh,Fin.last_add_one],by linarith⟩
    · rintro ⟨hh,rfl⟩
      have hv := congrArg Fin.val hh
      rw [Fin.val_add_one,Fin.val_zero] at hv
      split_ifs at hv with h
      rw [h,Fin.val_last]

theorem next_iff (hk : k ≠ 0) : k = j+1 ↔ k.val = j.val+1 := by
  rw [← Fin.val_eq_val,Fin.val_add_one]
  split_ifs with h
  · rw [h,Fin.val_last]
    have hu : k.val ≠ 0 := fun he => hk (Fin.ext he)
    omega
  · rfl

theorem run_next (hlt : j.val < k.val) (hk : k ≠ 0)
    (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) (he : run j u = run k v) :
    k = j+1 ∧ u = 1 ∧ v = 0 := by
  have h : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt hlt
  unfold run at he
  have hh : (k.val:ℝ) = (j.val:ℝ)+1 := by linarith [hu.2,hv.1]
  exact ⟨(next_iff hk).mpr (by exact_mod_cast hh),by linarith [hu.2,hv.1],
    by linarith [hu.2,hv.1]⟩

theorem run_eq (hj : j ≠ 0) (hk : k ≠ 0) (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) :
    run j u = run k v ↔ Cyclic j k u v := by
  constructor
  · intro he
    rcases lt_trichotomy j.val k.val with h|h|h
    · exact .inr (.inl (run_next h hk hu hv he))
    · obtain rfl := Fin.ext h
      exact .inl ⟨rfl,add_left_cancel he⟩
    · obtain ⟨h1,h2,h3⟩ := run_next h hj hv hu he.symm
      exact .inr (.inr ⟨h1,h3,h2⟩)
  · rintro (⟨rfl,rfl⟩|⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩)
    · rfl
    · simp [run,(next_iff hk).mp h]
    · simp [run,(next_iff hj).mp h]

end LeafRef
end
end SaddleShell
