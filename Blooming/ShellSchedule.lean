import ShellCoRotate

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {i : ι} {m n : Option ι} {u v : ℝ}

structure Schedule (A : Axes F) (C : Cuts F) where
  θ : ℝ → ι → ℝ
  cont : ∀ i, Continuous (fun u => θ u i)
  start : θ 0 = F.φ
  finish : θ 1 = fun _ => π
  safe : ∀ u, u ∈ UnitRange → A.Safe C (θ u)

namespace Schedule
variable (S : Schedule A C)

def run (a : C.Mark m) (u : ℝ) : Point :=
  if u ≤ 1 then a.world (1-u) else A.carry (S.θ (u-1)) a

theorem continuous (a : C.Mark m) : Continuous (S.run a) := by
  unfold run
  apply Continuous.if_le
  · exact a.cont.comp (continuous_const.sub continuous_id)
  · exact (A.carry_cont S.cont a).comp (continuous_id.sub continuous_const)
  · exact continuous_id
  · exact continuous_const
  · intro t ht
    change t = 1 at ht
    simp [ht,S.start,A.carry_initial]

@[simp] theorem initial (a : C.Mark m) : S.run a 0 = (F.panel m).physical a.pos := by
  simp [run,a.at_one]

@[simp] theorem opened (a : C.Mark m) : S.run a 1 = a.world 0 := by simp [run]

@[simp] theorem flat (a : C.Mark m) : S.run a 2 = A.carry (fun _ => π) a := by
  rw [run,ite_eq_right (by norm_num : ¬ (2:ℝ) ≤ 1),show (2:ℝ)-1=1 by norm_num,S.finish]

theorem rigid (a b : C.Mark m)
    (he : a.mode = b.mode) (hl : m = none ∨ (a.Rear ↔ b.Rear))
    (hu : u ∈ Icc (0:ℝ) 2) :
    sqDist (S.run a u) (S.run b u) = sqDist (S.run a 0) (S.run b 0) := by
  rw [S.initial,S.initial,← a.at_one,← b.at_one]
  unfold run
  split
  · rename_i h
    exact a.rigid b he ⟨by linarith,by linarith [hu.1]⟩
  · exact A.co_rigid _ _ _ he hl

theorem contacts (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Icc (0:ℝ) 2)
    (he : S.run a u = S.run b u) (hv : v ∈ Icc (0:ℝ) u) :
    S.run a v = S.run b v := by
  unfold run at he ⊢
  split at he
  · rename_i h
    have hh := hv.2.trans h
    rw [ite_eq_left hh,ite_eq_left hh]
    exact a.monotone b ⟨by linarith,by linarith [hu.1]⟩ he (1-v)
      ⟨by linarith [hv.2],by linarith [hv.1]⟩
  · rename_i h
    have hs := S.safe (u-1) ⟨by linarith,by linarith [hu.2]⟩
    split
    · rename_i h1
      have hh := A.co_contact hs a b he F.φ
      rw [A.carry_initial,A.carry_initial] at hh
      exact a.monotone b ⟨le_rfl,zero_le_one⟩ hh (1-v) ⟨by linarith,by linarith [hv.1]⟩
    · exact A.co_contact hs a b he _

theorem original (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Icc (0:ℝ) 2)
    (he : S.run a u = S.run b u) :
    (F.panel m).physical a.pos = (F.panel n).physical b.pos := by
  rw [← S.initial a,← S.initial b]
  exact S.contacts a b hu he ⟨le_rfl,hu.1⟩

theorem persistent (a : C.Mark m) (b : C.Mark n)
    (he : a.world 0 = b.world 0) (hu : u ∈ Icc (0:ℝ) 2) :
    S.run a u = S.run b u := by
  unfold run
  split
  · rename_i h
    exact a.monotone b ⟨le_rfl,zero_le_one⟩ he (1-u) ⟨by linarith,by linarith [hu.1]⟩
  · have hs := S.safe 0 ⟨le_rfl,zero_le_one⟩
    rw [S.start] at hs
    exact A.co_contact hs a b (by rw [A.carry_initial,A.carry_initial,he]) _

theorem simultaneous (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Ioc (0:ℝ) 2) :
    S.run a u = S.run b u ↔ a.world 0 = b.world 0 := by
  refine ⟨fun he => ?_,fun h => S.persistent a b h ⟨hu.1.le,hu.2⟩⟩
  by_cases h : 1 ≤ u
  · have hh := S.contacts a b ⟨hu.1.le,hu.2⟩ he ⟨zero_le_one,h⟩
    simpa using hh
  have hl : u ≤ 1 := le_of_not_ge h
  unfold run at he
  rw [ite_eq_left hl,ite_eq_left hl] at he
  have ht : 1-u ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith [hu.1]⟩
  cases m <;> cases n
  · have same := (F.panel none).F.trace_contact (C.fixed_bridge none)
      a.material b.material (F.panel none).positive ht ((F.panel none).E.injective he)
    rcases same.2 with hmode|hp
    · simp only [Cuts.Mark.world,Cuts.Mark.localAt,same.1,hmode]
    · have hq := same.1 ▸ hp
      rw [a.fixed_at_zero hp,b.fixed_at_zero hq,a.at_one,b.at_one,same.1]
  · exact a.neighbor b ht he 0
  · exact (b.neighbor a ht he.symm 0).symm
  · rename_i i j
    by_cases heq : i = j
    · subst j
      have same := (F.panel (some i)).F.trace_contact (C.fixed_bridge (some i))
        a.material b.material (F.panel (some i)).positive ht ((F.panel (some i)).E.injective he)
      rcases same.2 with hmode|hp
      · simp only [Cuts.Mark.world,Cuts.Mark.localAt,same.1,hmode]
      · have hq := same.1 ▸ hp
        rw [a.fixed_at_zero hp,b.fixed_at_zero hq,a.at_one,b.at_one,same.1]
    exact (a.distinct b heq ⟨ht.1,ht.2.le⟩ he).elim

end Schedule
end
end SaddleShell
