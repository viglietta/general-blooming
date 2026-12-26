import ShellBloom

namespace SaddleShell
noncomputable section
open Set Real

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ}
    {C : Cuts F} {A : Axes F} {m n : Option ι} {u : ℝ}

def Docking.net (B : Docking A C) (a : C.Mark m) := B.releaseAt a 2

theorem Docking.flat_net (B : Docking A C) (safe : A.Safe C (fun _ => π))
    (a : C.Mark m) (b : C.Mark n) :
    (B.frame (B.net a)).2.1 = 0 ∧
    (B.net a = B.net b → (F.panel m).physical a.pos = (F.panel n).physical b.pos) :=
  ⟨B.release_flat a,fun he => A.co_original safe a b
    ((B.release_contact a b ⟨by norm_num,le_rfl⟩).mp he)⟩

namespace Schedule
variable (S : Schedule A C) (B : Docking A C)

def bloom (a : C.Mark m) (u : ℝ) : Point :=
  if u ≤ 2 then S.run a u else B.releaseAt a (u-2)

theorem bloom_cont (a : C.Mark m) : Continuous (S.bloom B a) := by
  unfold bloom
  apply Continuous.if_le
  · exact S.continuous a
  · exact (B.release_cont a).comp (continuous_id.sub continuous_const)
  · exact continuous_id
  · exact continuous_const
  · intro t ht
    change t = 2 at ht
    simp [ht]

@[simp] theorem bloom_start (a : C.Mark m) :
    S.bloom B a 0 = (F.panel m).physical a.pos := by simp [bloom]

@[simp] theorem bloom_end (a : C.Mark m) : S.bloom B a 4 = B.net a := by
  rw [bloom,ite_eq_right (by norm_num : ¬ (4:ℝ) ≤ 2),show (4:ℝ)-2=2 by norm_num]
  rfl

theorem bloom_rigid {a b : C.Mark m} {l : Cuts.Label F m}
    (ha : a.on l) (hb : b.on l) (hu : u ∈ Icc (0:ℝ) 4) :
    sqDist (S.bloom B a u) (S.bloom B b u) =
      sqDist ((F.panel m).physical a.pos) ((F.panel m).physical b.pos) := by
  obtain ⟨he,hl⟩ := Cuts.Mark.rigidity_key ha hb
  unfold bloom
  split
  · rename_i h
    simpa using S.rigid a b he hl (show u ∈ Icc (0:ℝ) 2 from ⟨hu.1,h⟩)
  · rw [B.final_rigid ha hb,a.at_one,b.at_one]

theorem bloom_contact (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Ioc (0:ℝ) 4) :
    S.bloom B a u = S.bloom B b u ↔ a.world 0 = b.world 0 := by
  unfold bloom
  split
  · rename_i h
    exact S.simultaneous a b ⟨hu.1,h⟩
  · rename_i h
    rw [B.release_contact a b (show u-2 ∈ Icc (0:ℝ) 2 from
      ⟨by linarith,by linarith [hu.2]⟩),← S.flat a,← S.flat b]
    exact S.simultaneous a b ⟨by norm_num,le_rfl⟩

theorem bloom_safe (a : C.Mark m) (b : C.Mark n) (hu : u ∈ Icc (0:ℝ) 4)
    (he : S.bloom B a u = S.bloom B b u) :
    (F.panel m).physical a.pos = (F.panel n).physical b.pos := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    simpa using he
  exact a.original b ⟨le_rfl,zero_le_one⟩ ((S.bloom_contact B a b ⟨h,hu.2⟩).mp he)

theorem bloom_retains (a : C.Mark m) (b : C.Mark n) (ha : a.held) (hb : b.held)
    (he : (F.panel m).physical a.pos = (F.panel n).physical b.pos)
    (hu : u ∈ Icc (0:ℝ) 4) :
    S.bloom B a u = S.bloom B b u := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    simpa using he
  rw [S.bloom_contact B a b ⟨h,hu.2⟩,a.stationary ha,b.stationary hb,he]

end Schedule

structure Motion (B : Docking A C) where
  move : ∀ {m}, C.Mark m → ℝ → Point
  continuous : ∀ {m} (a : C.Mark m), Continuous (move a)
  start : ∀ {m} (a : C.Mark m), move a 0 = (F.panel m).physical a.pos
  finish : ∀ {m} (a : C.Mark m), move a 4 = B.net a
  flat : ∀ {m} (a : C.Mark m), (B.frame (move a 4)).2.1 = 0
  rigid : ∀ {m} {a b : C.Mark m} {l : Cuts.Label F m}, a.on l → b.on l →
    ∀ u ∈ Icc (0:ℝ) 4, sqDist (move a u) (move b u) =
      sqDist ((F.panel m).physical a.pos) ((F.panel m).physical b.pos)
  safe : ∀ {m n} (a : C.Mark m) (b : C.Mark n), ∀ u ∈ Icc (0:ℝ) 4,
    move a u = move b u → (F.panel m).physical a.pos = (F.panel n).physical b.pos
  retains : ∀ {m n} (a : C.Mark m) (b : C.Mark n), a.held → b.held →
    (F.panel m).physical a.pos = (F.panel n).physical b.pos →
    ∀ u ∈ Icc (0:ℝ) 4, move a u = move b u
  contacts : ∀ {m n} (a : C.Mark m) (b : C.Mark n), ∀ u ∈ Ioc (0:ℝ) 4,
    move a u = move b u ↔ a.world 0 = b.world 0

def Schedule.motion (S : Schedule A C) (B : Docking A C) : Motion B where
  move := S.bloom B
  continuous := S.bloom_cont B
  start := S.bloom_start B
  finish := S.bloom_end B
  flat a := by rw [S.bloom_end]; exact B.release_flat a
  rigid ha hb _ hu := S.bloom_rigid B ha hb hu
  safe a b _ hu := S.bloom_safe B a b hu
  retains a b ha hb he _ hu := S.bloom_retains B a b ha hb he hu
  contacts a b _ hu := S.bloom_contact B a b hu

theorem closed_shell [Fintype ι] (S : Schedule A C) (B : Docking A C) :
    (∃ b : Metric.closedBall center3 (1/2) ≃ₜ F.solid,
     ∃ s : Metric.sphere center3 (1/2) ≃ₜ F.skin,
       ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point)) ∧
    ∃ M : Motion B, F.skin = {R | ∃ m, ∃ a : C.Mark m, M.move a 0 = R} := by
  refine ⟨F.geometric_ball,S.motion B,?_⟩
  rw [C.starts_on_skin]
  ext R
  constructor
  · rintro ⟨m,a,h⟩
    exact ⟨m,a,((S.motion B).start a).trans (a.at_one.symm.trans h)⟩
  · rintro ⟨m,a,h⟩
    exact ⟨m,a,a.at_one.trans (((S.motion B).start a).symm.trans h)⟩

end
end SaddleShell
