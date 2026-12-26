import Walls

namespace FreeNet
noncomputable section
variable {E V : Type}
open Aux

theorem Gate.shrink {g : Gate E} {f : E → Prop} {b z : ℝ}
    (h : g.tests f (1/2) b) (he : |b-z| ≤ 1/2) : g.tests f 0 z := by
  rw [abs_le] at he
  cases g <;> simp only [Gate.tests] at * <;> grind

def guarded (x y : ℝ) := -2 ≤ x ∧ x ≤ 5 ∧ (x ≤ 2 ∨ y = 5)

theorem guarded.small {x y : ℝ} (h : |x| ≤ 2) : guarded x y :=
  ⟨(abs_le.mp h).1, (abs_le.mp h).2.trans (by norm_num), .inl (abs_le.mp h).2⟩

theorem guarded.bound {x y : ℝ} (h : guarded x y) : |x| ≤ 5 := by
  rw [abs_le]
  unfold guarded at h
  grind

theorem guarded.walls {x y a b c : ℝ} (h : guarded x y)
    (ha : |x-a| ≤ 1/2) (hb : |y-b| ≤ 1/2) : Walls a b c := by
  rw [abs_le] at ha hb
  unfold guarded at h
  unfold Walls
  have := le_abs_self b
  grind

def ordered (r : State E V) :=
  (∀ i, guarded (r.1.1 i) (r.2 p)) ∧
  (∀ k, k = u ∨ k = v ∨ k = w → guarded (r.2 k) (r.2 p)) ∧
  (∀ k, k = s ∨ k = t → guarded (r.2 k) (r.2 g)) ∧
  (∀ k, k = p ∨ k = q → guarded (r.2 k) (r.2 s)) ∧
  (∀ j, guarded (r.1.2 j) (r.2 v)) ∧
  -2 ≤ r.2 g ∧ r.2 g ≤ 5 ∧ (r.2 g ≤ 2 ∨ ∀ i, 2 ≤ r.1.1 i)

theorem ordered.bounds {r : State E V} (h : ordered r) :
    (∀ i, |r.1.1 i| ≤ 5) ∧ (∀ j, |r.1.2 j| ≤ 5) ∧ ∀ k, |r.2 k| ≤ 5 := by
  obtain ⟨e,a,b,c,d,g₁,g₂,_⟩ := h
  refine ⟨fun i => (e i).bound,fun j => (d j).bound,?_⟩
  intro k
  cases k
  · exact (b _ (.inl rfl)).bound
  · exact (b _ (.inr rfl)).bound
  · exact (a _ (.inl rfl)).bound
  · exact (a _ (.inr (.inl rfl))).bound
  · exact (a _ (.inr (.inr rfl))).bound
  · rw [abs_le]; grind
  · exact (c _ (.inl rfl)).bound
  · exact (c _ (.inr rfl)).bound

theorem ordered.avoids {r z : State E V} (h : ordered r) (j₀ : V)
    (hz : Near r z) : barriers j₀ z := by
  obtain ⟨e,a,b,c,d,g₁,_,go⟩ := h
  obtain ⟨x,y,w'⟩ := hz
  refine ⟨fun i => (e i).walls (x i) (w' _), fun k hk => (a k hk).walls (w' k) (w' _),
    fun k hk => (b k hk).walls (w' k) (w' _), fun k hk => (c k hk).walls (w' k) (w' _),
    fun j => (d j).walls (y j) (w' _),?_,?_⟩
  · have := abs_le.mp (w' g)
    intro hn
    linarith
  · intro hg i _
    have := abs_le.mp (w' g)
    have hxi := abs_le.mp (x i)
    rcases go with lo|hi
    · linarith
    · linarith [hi i]

namespace Network
variable (G : Network E V)

theorem clearance (j₀ : V) {r : State E V} (h : ordered r)
    (ok : ∀ j, (G.gate j).tests (fun i => 2 ≤ G.score r.1.1 j i ∨ r.1.1 i = 5)
      (1/2) (r.1.2 j)) : r ∈ G.clear j₀ := by
  refine ⟨h.bounds, fun z hz => ⟨h.avoids j₀ hz, fun j _ =>
    Gate.mono (Gate.shrink (ok j) (hz.2.1 j)) ?_⟩⟩
  intro i hi hi'
  have near := abs_le.mp (hz.1 i)
  have le := le_abs_self (z.1.1 i)
  unfold score at *
  split_ifs at * <;> grind

theorem core_clear (j₀ : V) {r : Board E V} (h : r ∈ G.core) :
    (r, fun _ => 0) ∈ G.clear j₀ := by
  apply G.clearance
  · refine ⟨fun i => guarded.small (h.1 i), ?_, ?_, ?_,
      fun j => guarded.small (h.2 j).1, ?_⟩ <;> norm_num [guarded]
  · exact fun j => Gate.mono (h.2 j).2 (fun _ hi => .inl hi.ge)

theorem internal (j₀ : V) (hp : G.protectedOR) {a b : E → Bool} (ha : G.legal a)
    (h : Relation.ReflTransGen (Flip G.legal) a b) :
    JoinedIn (G.clear j₀) (G.start a) (G.start b) := by
  obtain ⟨p,ok⟩ := G.lift_path hp ha h
  exact ⟨⟨⟨fun t => (p t, fun _ => 0), by fun_prop⟩,
    by simp [start], by simp [start]⟩, fun t => G.core_clear j₀ (ok t)⟩

end Network
end
end FreeNet
